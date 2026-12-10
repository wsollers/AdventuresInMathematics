/-! # Sums over a finite coordinate index -/
namespace Aim

universe u

def finSum {V : Type u} [Zero V] [Add V] {n : Nat} (f : Fin n → V) : V :=
  Fin.foldr n (fun i acc => f i + acc) 0

end Aim
