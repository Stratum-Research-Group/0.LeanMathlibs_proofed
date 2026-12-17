import Desingularization.FunctorialResolution.Ingredients.NormalizationSections
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.Ingredients
open scoped nonZeroDivisors

namespace Desingularization.FunctorialResolution.IntegralClosureOfIdeals

section

variable {A : Type u} [CommRing A] (K : Type u) [CommRing K] [Algebra A K]

noncomputable def integralOverIdealSubmodule (J : Ideal A) : Submodule A K := (normalBireesData (K := K) J ⊤).piece (1, 0)

variable {K}

theorem mem_integralOverIdealSubmodule {J : Ideal A} {x : K} : x ∈ integralOverIdealSubmodule K J ↔ IsIntegralOverIdeal J x := by
  change IsIntegral (bireesAlgebra K J (J * ⊤)) (AddMonoidAlgebra.single ((1 : ℕ), (0 : ℕ)) x) ↔ _
  rw [← integralOverIdeal_bipow_iff_isIntegral_single]
  simp

theorem isIntegral_of_isIntegralOverIdeal {J : Ideal A} {x : K} (h : IsIntegralOverIdeal J x) : IsIntegral A x := by
  obtain ⟨n, a, -, h⟩ := h
  exact isIntegral_of_monic_equation a h

end

section

variable {A : Type u} [CommRing A]

theorem isIntegral_rees_of_mem (J : Ideal A) {F : AddMonoidAlgebra (FractionRing A) (ℕ × ℕ)}
    (hF : F ∈ bireesAlgebra (A := integralClosure A (FractionRing A)) (FractionRing A)
      (J.map (algebraMap A (integralClosure A (FractionRing A)))) ⊤) :
    IsIntegral (bireesAlgebra (A := A) (FractionRing A) J ⊤) F := by
  set B := integralClosure A (FractionRing A)
  set R := bireesAlgebra (A := A) (FractionRing A) J ⊤
  have hzero : ∀ c : B, IsIntegral R (AddMonoidAlgebra.single (0 : ℕ × ℕ) (c : FractionRing A)) := by
    intro c
    have h1 : IsIntegral A (AddMonoidAlgebra.single (0 : ℕ × ℕ) (c : FractionRing A)) :=
      c.2.map (AddMonoidAlgebra.singleZeroAlgHom (R := A) (A := FractionRing A) (M := ℕ × ℕ))
    exact h1.tower_top
  have hgen : ∀ ν : ℕ × ℕ, ∀ a ∈ J ^ ν.1,
      IsIntegral R (AddMonoidAlgebra.single ν (algebraMap A (FractionRing A) a)) := by
    intro ν a ha
    have hmem : AddMonoidAlgebra.single ν (algebraMap A (FractionRing A) a) ∈ R := by
      intro μ
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hμ
      · subst hμ
        exact mem_bireesCoeffModule.2 ⟨a, by simpa [Ideal.top_pow] using ha, rfl⟩
      · exact Submodule.zero_mem _
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : R))
  have hsingle : ∀ ν : ℕ × ℕ, ∀ b ∈ (J.map (algebraMap A B)) ^ ν.1,
      IsIntegral R (AddMonoidAlgebra.single ν (b : FractionRing A)) := by
    intro ν b hb
    rw [← Ideal.map_pow] at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      simpa using hgen ν a ha
    | zero => simpa using (isIntegral_zero : IsIntegral R (0 : AddMonoidAlgebra (FractionRing A) (ℕ × ℕ)))
    | add x y _ _ hx hy =>
      simpa [AddMonoidAlgebra.single_add] using hx.add hy
    | smul c x _ hx =>
      have h := (hzero c).mul hx
      rw [AddMonoidAlgebra.single_mul_single, zero_add] at h
      simpa using h
  rw [← AddMonoidAlgebra.sum_coeff_single F]
  refine IsIntegral.sum _ fun ν _ => ?_
  obtain ⟨b, hb, hbF⟩ := mem_bireesCoeffModule.1 (hF ν)
  rw [← hbF]
  exact hsingle ν b (by simpa [Ideal.top_pow] using hb)

theorem mem_integralClosureIdeal_iff (J : Ideal A) (y : integralClosure A (FractionRing A)) :
    y ∈ integralClosureSet (J.map (algebraMap A (integralClosure A (FractionRing A)))) ↔
      IsIntegralOverIdeal J (y : FractionRing A) := by
  rw [← integralOverIdeal_self_iff]
  constructor
  · intro h
    have h1 : IsIntegralOverIdeal (J.map (algebraMap A (integralClosure A (FractionRing A))))
        (y : FractionRing A) := by
      have h2 := integralOverIdeal_map (A := integralClosure A (FractionRing A))
        (K := integralClosure A (FractionRing A)) (B := integralClosure A (FractionRing A))
        (KB := FractionRing A) (algebraMap (integralClosure A (FractionRing A)) (FractionRing A))
        rfl h
      simpa using h2
    have h3 := isIntegral_single_of_integralOverIdeal (ν := ((1 : ℕ), (0 : ℕ)))
      (I := J.map (algebraMap A (integralClosure A (FractionRing A)))) (J := ⊤) (by simpa using h1)
    have h4 := isIntegral_trans_subalgebra
      (S := (bireesAlgebra (A := integralClosure A (FractionRing A)) (FractionRing A)
        (J.map (algebraMap A (integralClosure A (FractionRing A)))) ⊤).restrictScalars A)
      (R := bireesAlgebra (A := A) (FractionRing A) J ⊤)
      (fun s hs => isIntegral_rees_of_mem J hs) h3
    simpa using integralOverIdeal_of_isIntegral_single h4
  · rintro ⟨n, a, ha, h⟩
    refine ⟨n, fun i => algebraMap A (integralClosure A (FractionRing A)) (a i), fun i => ?_, ?_⟩
    · rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (ha i)
    · apply Subtype.ext
      simpa using h

end

end Desingularization.FunctorialResolution.IntegralClosureOfIdeals
