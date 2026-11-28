//! Closedness and substitution. Spec §1.4 and §2.

use std::collections::BTreeSet;
use std::rc::Rc;

use super::syntax::*;

/// Spec: `is_closed` (lang.v:49-59@4b96b6d). Returns the first free variable
/// found, if any (so `None` means closed). `bound` plays the role of `X`.
pub fn first_free_var(bound: &mut Vec<Rc<str>>, e: &Expr) -> Option<Rc<str>> {
    match e {
        Expr::Var(x) => (!bound.iter().any(|y| y == x)).then(|| x.clone()),
        Expr::Lit(_) | Expr::Intrinsic(_) => None,
        // `Rec f xl e => is_closed (f :b: xl +b+ X) e`
        Expr::Rec(f, xl, body) => {
            let n = bound.len();
            bound.extend(f.name().map(Rc::from));
            bound.extend(xl.iter().filter_map(|b| b.name().map(Rc::from)));
            let r = first_free_var(bound, body);
            bound.truncate(n);
            r
        }
        Expr::BinOp(_, a, b) | Expr::Write(_, a, b) | Expr::Free(a, b) => {
            first_free_var(bound, a).or_else(|| first_free_var(bound, b))
        }
        Expr::App(a, el) | Expr::Case(a, el) => {
            first_free_var(bound, a).or_else(|| el.iter().find_map(|e| first_free_var(bound, e)))
        }
        Expr::Read(_, a) | Expr::Alloc(a) | Expr::Fork(a) => first_free_var(bound, a),
        Expr::Cas(a, b, c) => first_free_var(bound, a)
            .or_else(|| first_free_var(bound, b))
            .or_else(|| first_free_var(bound, c)),
    }
}

pub fn is_closed(e: &Expr) -> bool {
    first_free_var(&mut Vec::new(), e).is_none()
}

/// All free variables of `e`, sorted.
pub fn free_vars(e: &Expr) -> BTreeSet<Rc<str>> {
    fn go(bound: &mut Vec<Rc<str>>, e: &Expr, out: &mut BTreeSet<Rc<str>>) {
        match e {
            Expr::Var(x) => {
                if !bound.iter().any(|y| y == x) {
                    out.insert(x.clone());
                }
            }
            Expr::Lit(_) | Expr::Intrinsic(_) => {}
            Expr::Rec(f, xl, body) => {
                let n = bound.len();
                bound.extend(f.name().map(Rc::from));
                bound.extend(xl.iter().filter_map(|b| b.name().map(Rc::from)));
                go(bound, body, out);
                bound.truncate(n);
            }
            Expr::BinOp(_, a, b) | Expr::Write(_, a, b) | Expr::Free(a, b) => {
                go(bound, a, out);
                go(bound, b, out);
            }
            Expr::App(a, el) | Expr::Case(a, el) => {
                go(bound, a, out);
                el.iter().for_each(|e| go(bound, e, out));
            }
            Expr::Read(_, a) | Expr::Alloc(a) | Expr::Fork(a) => go(bound, a, out),
            Expr::Cas(a, b, c) => {
                go(bound, a, out);
                go(bound, b, out);
                go(bound, c, out);
            }
        }
    }
    let mut out = BTreeSet::new();
    go(&mut Vec::new(), e, &mut out);
    out
}

/// Spec: `subst x es e` (lang.v:128-143@4b96b6d).
///
/// Implemented to return `None` when the result is identical to `e`, so that
/// unchanged subtrees are shared rather than copied. This is the same function
/// as the spec's: where no `Var x` is reached, `subst` rebuilds `e` unchanged.
pub fn subst(x: &str, es: &E, e: &E) -> E {
    subst_opt(x, es, e).unwrap_or_else(|| e.clone())
}

fn subst_opt(x: &str, es: &E, e: &E) -> Option<E> {
    let s = |a: &E| subst_opt(x, es, a);
    let pick = |new: Option<E>, old: &E| new.unwrap_or_else(|| old.clone());
    match &**e {
        // `Var y => if bool_decide (y = x) then es else Var y`
        Expr::Var(y) => (&**y == x).then(|| es.clone()),
        Expr::Lit(_) | Expr::Intrinsic(_) => None,
        // `Rec f xl $ if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es e else e`
        Expr::Rec(f, xl, body) => {
            let shadowed = f.name() == Some(x) || xl.iter().any(|b| b.name() == Some(x));
            if shadowed {
                None
            } else {
                s(body).map(|b| Rc::new(Expr::Rec(f.clone(), xl.clone(), b)))
            }
        }
        Expr::BinOp(op, a, b) => {
            let (na, nb) = (s(a), s(b));
            (na.is_some() || nb.is_some())
                .then(|| Rc::new(Expr::BinOp(*op, pick(na, a), pick(nb, b))))
        }
        Expr::Write(o, a, b) => {
            let (na, nb) = (s(a), s(b));
            (na.is_some() || nb.is_some())
                .then(|| Rc::new(Expr::Write(*o, pick(na, a), pick(nb, b))))
        }
        Expr::Free(a, b) => {
            let (na, nb) = (s(a), s(b));
            (na.is_some() || nb.is_some()).then(|| Rc::new(Expr::Free(pick(na, a), pick(nb, b))))
        }
        Expr::Cas(a, b, c) => {
            let (na, nb, nc) = (s(a), s(b), s(c));
            (na.is_some() || nb.is_some() || nc.is_some())
                .then(|| Rc::new(Expr::Cas(pick(na, a), pick(nb, b), pick(nc, c))))
        }
        Expr::Read(o, a) => s(a).map(|a| Rc::new(Expr::Read(*o, a))),
        Expr::Alloc(a) => s(a).map(|a| Rc::new(Expr::Alloc(a))),
        Expr::Fork(a) => s(a).map(|a| Rc::new(Expr::Fork(a))),
        Expr::App(a, el) | Expr::Case(a, el) => {
            let na = s(a);
            let nel: Vec<Option<E>> = el.iter().map(s).collect();
            if na.is_none() && nel.iter().all(Option::is_none) {
                return None;
            }
            let a2 = pick(na, a);
            let el2: Vec<E> = nel.into_iter().zip(el).map(|(n, o)| pick(n, o)).collect();
            Some(Rc::new(match &**e {
                Expr::App(..) => Expr::App(a2, el2),
                _ => Expr::Case(a2, el2),
            }))
        }
    }
}

/// Spec: `subst' mx es` (lang.v:145-146@4b96b6d).
pub fn subst_binder(b: &Binder, es: &E, e: &E) -> E {
    match b {
        Binder::Named(x) => subst(x, es, e),
        Binder::Anon => e.clone(),
    }
}

/// Spec: `subst_l xl esl e` (lang.v:148-153@4b96b6d):
///
/// ```coq
/// | x::xl, es::esl => subst' x es <$> subst_l xl esl e
/// ```
///
/// The substitution for the *last* binder is applied first, so when a name
/// occurs twice in `xl` the last occurrence wins. Returns `None` when the
/// lengths differ.
pub fn subst_l(xl: &[Binder], esl: &[E], e: &E) -> Option<E> {
    if xl.len() != esl.len() {
        return None;
    }
    let mut out = e.clone();
    for (x, es) in xl.iter().zip(esl).rev() {
        out = subst_binder(x, es, &out);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::super::parser::parse_expr;
    use super::*;

    #[test]
    fn subst_stops_at_rebinding_rec() {
        let e = parse_expr(r#"(λ: ["x"], "x") ["x"]"#).unwrap();
        let r = subst("x", &Expr::int(5), &e);
        assert_eq!(r, parse_expr(r#"(λ: ["x"], "x") [#5]"#).unwrap());
    }

    #[test]
    fn subst_l_last_binder_wins() {
        let xl = [Binder::named("x"), Binder::named("x")];
        let r = subst_l(&xl, &[Expr::int(1), Expr::int(2)], &Expr::var("x")).unwrap();
        assert_eq!(r, Expr::int(2));
    }

    #[test]
    fn subst_l_arity_mismatch() {
        assert!(subst_l(&[Binder::named("x")], &[], &Expr::var("x")).is_none());
    }

    #[test]
    fn closedness() {
        assert!(is_closed(
            &parse_expr(r#"rec: "f" ["x"] := "f" ["x"]"#).unwrap()
        ));
        assert!(!is_closed(&parse_expr(r#"λ: ["x"], "y""#).unwrap()));
    }
}
