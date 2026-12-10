import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open MvPolynomial
open scoped BigOperators

abbrev BeluhovKernel.Parameters := MvPolynomial (Fin 3) ℚ
abbrev BeluhovKernel.K := FractionRing BeluhovKernel.Parameters

noncomputable def BeluhovKernel.a : BeluhovKernel.K :=
  algebraMap BeluhovKernel.Parameters BeluhovKernel.K (X 0)

noncomputable def BeluhovKernel.b : BeluhovKernel.K :=
  algebraMap BeluhovKernel.Parameters BeluhovKernel.K (X 1)

noncomputable def BeluhovKernel.c : BeluhovKernel.K :=
  algebraMap BeluhovKernel.Parameters BeluhovKernel.K (X 2)

structure BeluhovKernel.GRType where
  n₁ : ℕ
  n₂ : ℕ
  n₃ : ℕ

def BeluhovKernel.order (t : BeluhovKernel.GRType) : ℕ :=
  t.n₁ + t.n₂ + t.n₃

def BeluhovKernel.proper (t : BeluhovKernel.GRType) : Prop :=
  0 < t.n₁ ∧ 0 < t.n₂ ∧ 0 < t.n₃ ∧
  Nat.gcd t.n₁ (Nat.gcd t.n₂ t.n₃) = 1 ∧
  t.n₁ ≠ t.n₂ ∧ t.n₁ ≠ t.n₃ ∧ t.n₂ ≠ t.n₃

abbrev BeluhovKernel.Exp (n : ℕ) := Fin n → Fin (n + 1)

/-- Degree, index weight, and odd-order parity weights from the gauge basis. -/
def BeluhovKernel.admissible {n : ℕ} (d : BeluhovKernel.Exp n) : Prop :=
  (∑ i : Fin n, (d i).val) = n ∧
  (∑ i : Fin n, i.val * (d i).val) = n * (n - 1) / 2 ∧
  (n % 2 = 1 →
    (∑ i : Fin n, if i.val % 2 = 0 then (d i).val else 0) = (n + 1) / 2 ∧
    (∑ i : Fin n, if i.val % 2 = 1 then (d i).val else 0) = n / 2)

noncomputable def BeluhovKernel.upsilon (n : ℕ) :
    Submodule BeluhovKernel.K (MvPolynomial (Fin n) BeluhovKernel.K) :=
  Submodule.span BeluhovKernel.K
    (Set.range fun d : {d : BeluhovKernel.Exp n // BeluhovKernel.admissible d} =>
      monomial (Finsupp.equivFunOnFinite.symm (fun i => (d.val i).val)) (1 : BeluhovKernel.K))

noncomputable def BeluhovKernel.x (n i : ℕ) : MvPolynomial (Fin n) BeluhovKernel.K :=
  if h : i < n then X ⟨i, h⟩ else 0

noncomputable def BeluhovKernel.quadratic (t : BeluhovKernel.GRType) :
    MvPolynomial (Fin (BeluhovKernel.order t)) BeluhovKernel.K :=
  C BeluhovKernel.a * BeluhovKernel.x (BeluhovKernel.order t) t.n₁ *
      BeluhovKernel.x (BeluhovKernel.order t) (t.n₂ + t.n₃) +
  C BeluhovKernel.b * BeluhovKernel.x (BeluhovKernel.order t) t.n₂ *
      BeluhovKernel.x (BeluhovKernel.order t) (t.n₃ + t.n₁) +
  C BeluhovKernel.c * BeluhovKernel.x (BeluhovKernel.order t) t.n₃ *
      BeluhovKernel.x (BeluhovKernel.order t) (t.n₁ + t.n₂)

noncomputable def BeluhovKernel.substitution (t : BeluhovKernel.GRType)
    (i : Fin (BeluhovKernel.order t)) :
    MvPolynomial (Fin (BeluhovKernel.order t)) BeluhovKernel.K :=
  if h : i.val + 1 < BeluhovKernel.order t then
    BeluhovKernel.x (BeluhovKernel.order t) 0 * X ⟨i.val + 1, h⟩
  else BeluhovKernel.quadratic t

noncomputable def BeluhovKernel.phi (t : BeluhovKernel.GRType) :
    MvPolynomial (Fin (BeluhovKernel.order t)) BeluhovKernel.K →ₗ[BeluhovKernel.K]
      MvPolynomial (Fin (BeluhovKernel.order t)) BeluhovKernel.K :=
  LinearMap.mulLeft BeluhovKernel.K
      (BeluhovKernel.x (BeluhovKernel.order t) 0 ^ (BeluhovKernel.order t - 2) *
        BeluhovKernel.quadratic t) -
    (aeval (BeluhovKernel.substitution t)).toLinearMap

/-- The kernel of the homogenized map restricted to the gauge-weight subspace. -/
noncomputable def BeluhovKernel.omega (t : BeluhovKernel.GRType) :
    Submodule BeluhovKernel.K (MvPolynomial (Fin (BeluhovKernel.order t)) BeluhovKernel.K) :=
  BeluhovKernel.upsilon (BeluhovKernel.order t) ⊓ LinearMap.ker (BeluhovKernel.phi t)

/-- Reverse the seed-variable indices while fixing the coefficient field. -/
noncomputable def BeluhovKernel.reverse (n : ℕ) :
    MvPolynomial (Fin n) BeluhovKernel.K →ₐ[BeluhovKernel.K]
      MvPolynomial (Fin n) BeluhovKernel.K :=
  aeval (fun i : Fin n => (X i.rev : MvPolynomial (Fin n) BeluhovKernel.K))

/-- Beluhov, arXiv:2602.24239v2, Conjecture 4(a), p. 24. -/
def wishpool_target_prop : Prop :=
  ∀ t : BeluhovKernel.GRType, BeluhovKernel.proper t →
    ∀ Φ : MvPolynomial (Fin (BeluhovKernel.order t)) BeluhovKernel.K,
      Φ ∈ BeluhovKernel.omega t →
        Φ = BeluhovKernel.reverse (BeluhovKernel.order t) Φ
