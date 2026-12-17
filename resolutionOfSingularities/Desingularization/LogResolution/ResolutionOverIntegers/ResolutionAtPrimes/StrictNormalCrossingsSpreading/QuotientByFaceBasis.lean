import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.QuotientByFaceFree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.RegularLocalRingQuotient
import Desingularization.CommutativeAlgebra.AddSubmonoidClosureEqTop
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness

theorem exists_sub_eq_of_mem_closure {r : ℕ} (F : AddSubmonoid (Fin r → ℤ)) {w : Fin r → ℤ}
    (hw : w ∈ AddSubgroup.closure (F : Set (Fin r → ℤ))) : ∃ f₁ ∈ F, ∃ f₂ ∈ F, w = f₁ - f₂ := by
  induction hw using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, F.zero_mem, by simp⟩
  | zero => exact ⟨0, F.zero_mem, 0, F.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, F.add_mem ha hc, b + d, F.add_mem hb hd, by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

theorem exists_isFacetFunctional_dual_basis {r n : ℕ} (Q F : AddSubmonoid (Fin r → ℤ))
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hFQ : F ≤ Q) (t : Fin n → Fin r → ℤ) (ht : ∀ i, t i ∈ Q)
    (hdec : ∀ a ∈ Q, ∃ (d : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ F ∧ f₂ ∈ F ∧ a + f₂ = f₁ + ∑ i, d i • t i)
    (hind : ∀ (m : Fin n → ℤ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ F → f₂ ∈ F → ∑ i, m i • t i = f₁ - f₂ → m = 0) :
    ∃ φ : Fin n → ((Fin r → ℤ) →+ ℤ), (∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) ∧ (∀ i, ∀ f ∈ F, φ i f = 0) ∧
      (∀ i j, φ i (t j) = if i = j then 1 else 0) := by
  classical
  set W := AddSubgroup.closure (F : Set (Fin r → ℤ)) with hW
  let π := QuotientAddGroup.mk' W
  let ψ : (Fin n → ℤ) →+ (Fin r → ℤ) :=
    { toFun := fun m => ∑ i, m i • t i
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
  have hψ : ∀ m, ψ m = ∑ i, m i • t i := fun _ => rfl
  let χ := π.comp ψ
  have hχ : ∀ m, χ m = π (∑ i, m i • t i) := fun _ => rfl
  have hπW : ∀ f ∈ F, π f = 0 := fun f hf => (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure hf)
  have hcast : ∀ d : Fin n → ℕ, ∑ i, d i • t i = ∑ i, ((d i : ℤ)) • t i := fun d => by
    simp [natCast_zsmul]
  have hdecπ : ∀ a ∈ Q, ∃ d : Fin n → ℕ, π a = χ (fun i => (d i : ℤ)) := by
    intro a ha
    obtain ⟨d, f₁, f₂, h₁, h₂, hs⟩ := hdec a ha
    refine ⟨d, ?_⟩
    have ha' : a = f₁ - f₂ + ∑ i, d i • t i := by
      have : a = a + f₂ - f₂ := by abel
      rw [this, hs]; abel
    rw [ha', map_add, map_sub, hπW f₁ h₁, hπW f₂ h₂, hχ, hcast]
    simp
  have hsurj : Function.Surjective χ := by
    intro x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective W x
    obtain ⟨c, hc, hcv⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.NormalAffineMonoid.exists_add_mem_of_closure_eq_top Q hQ v
    obtain ⟨d₁, e₁⟩ := hdecπ _ hcv
    obtain ⟨d₂, e₂⟩ := hdecπ _ hc
    refine ⟨(fun i => (d₁ i : ℤ)) - (fun i => (d₂ i : ℤ)), ?_⟩
    rw [map_sub, ← e₁, ← e₂, ← map_sub]
    congr 1
    abel
  have hinj : Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hmW : ψ m ∈ W := (QuotientAddGroup.eq_zero_iff _).1 hm
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := exists_sub_eq_of_mem_closure F hmW
    exact hind m f₁ f₂ h₁ h₂ he
  let E := AddEquiv.ofBijective χ ⟨hinj, hsurj⟩
  have hEχ : ∀ m, E.symm (χ m) = m := fun m => E.symm_apply_apply m
  let φ : Fin n → ((Fin r → ℤ) →+ ℤ) := fun i =>
    (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i).comp ((E.symm : _ →+ _).comp π)
  have hφ : ∀ i v, φ i v = E.symm (π v) i := fun _ _ => rfl
  have hφt : ∀ i j, φ i (t j) = if i = j then 1 else 0 := by
    intro i j
    have : π (t j) = χ (Pi.single j 1) := by
      rw [hχ]
      congr 1
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (by simp)]
      simp
    rw [hφ, this, hEχ, Pi.single_apply]
  have hφF : ∀ i, ∀ f ∈ F, φ i f = 0 := fun i f hf => by rw [hφ, hπW f hf, map_zero]; rfl
  refine ⟨φ, fun i => ⟨?_, ?_, ?_⟩, hφF, hφt⟩
  · intro a ha
    obtain ⟨d, hd⟩ := hdecπ a ha
    rw [hφ, hd, hEχ]
    exact Int.natCast_nonneg _
  · exact ⟨t i, ht i, by rw [hφt, if_pos rfl]⟩
  · intro b hb
    set m := E.symm (π b) with hmdef
    have hm : χ m = π b := E.apply_symm_apply (π b)
    have hmi : m i = 0 := hb
    have hbW : b - ψ m ∈ W := by
      have h0 : π (b - ψ m) = 0 := by
        rw [map_sub]
        show π b - χ m = 0
        rw [hm, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).1 h0
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := exists_sub_eq_of_mem_closure F hbW
    have hval : ∀ (f : Fin r → ℤ), f ∈ F → ∀ (d : Fin n → ℕ), φ i (f + ∑ j, d j • t j) = (d i : ℤ) := by
      intro f hf d
      rw [map_add, hφF i f hf, zero_add, map_sum]
      simp_rw [map_nsmul, hφt i]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), smul_zero]) (by simp)]
      simp
    refine ⟨f₁ + ∑ j, (m j).toNat • t j, Q.add_mem (hFQ h₁) (Q.sum_mem fun j _ => Q.nsmul_mem (ht j) _),
      f₂ + ∑ j, (-m j).toNat • t j, Q.add_mem (hFQ h₂) (Q.sum_mem fun j _ => Q.nsmul_mem (ht j) _),
      by rw [hval f₁ h₁]; simp [hmi], by rw [hval f₂ h₂]; simp [hmi], ?_⟩
    have hsplit : ψ m = ∑ j, (m j).toNat • t j - ∑ j, (-m j).toNat • t j := by
      rw [hψ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]
    have hb' : b = ψ m + (f₁ - f₂) := by rw [← he]; abel
    rw [hb', hsplit]
    abel

def QuotientByFaceHasBasisOfRegular (Λ : Type u) [CommRing Λ] : Prop := ∀ {r c : ℕ}
  (Q : AddSubmonoid (Fin r → ℤ)) (𝔭 : Ideal (ToricPolynomialRing Λ Q c)) [𝔭.IsPrime], IsToric Q →
  IsRegularLocalRing (Localization.AtPrime 𝔭) →
  ∃ (n : ℕ) (t : Fin n → Fin r → ℤ), (∀ i, t i ∈ Q) ∧
    (∀ a ∈ Q, ∃ (d : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ) (h₁ : f₁ ∈ Q) (h₂ : f₂ ∈ Q), toricMonomial Λ Q c ⟨f₁, h₁⟩ ∉ 𝔭 ∧
      toricMonomial Λ Q c ⟨f₂, h₂⟩ ∉ 𝔭 ∧ a + f₂ = f₁ + ∑ i, d i • t i) ∧
    (∀ (m : Fin n → ℤ) (f₁ f₂ : Fin r → ℤ) (h₁ : f₁ ∈ Q) (h₂ : f₂ ∈ Q), toricMonomial Λ Q c ⟨f₁, h₁⟩ ∉ 𝔭 →
      toricMonomial Λ Q c ⟨f₂, h₂⟩ ∉ 𝔭 → ∑ i, m i • t i = f₁ - f₂ → m = 0)

theorem quotientByFaceFreeOfRegular_of_hasBasis (Λ : Type u) [CommRing Λ] (hC : QuotientByFaceHasBasisOfRegular Λ) : QuotientByFaceFreeOfRegular Λ := by
  intro r c Q 𝔭 _ hQ hreg
  obtain ⟨n, t, ht, hdec, hind⟩ := hC Q 𝔭 hQ hreg
  let F : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {q | ∃ hq : q ∈ Q, toricMonomial Λ Q c ⟨q, hq⟩ ∉ 𝔭}
      zero_mem' := ⟨Q.zero_mem, by
        have h1 : toricMonomial Λ Q c ⟨0, Q.zero_mem⟩ = 1 := by
          show MvPolynomial.C (AddMonoidAlgebra.single (0 : Q) 1) = 1
          rw [← AddMonoidAlgebra.one_def, map_one]
        rw [h1]
        exact (Ideal.ne_top_iff_one 𝔭).1 (Ideal.IsPrime.ne_top inferInstance)⟩
      add_mem' := by
        rintro a b ⟨ha, hua⟩ ⟨hb, hub⟩
        refine ⟨Q.add_mem ha hb, ?_⟩
        have h2 : toricMonomial Λ Q c ⟨a + b, Q.add_mem ha hb⟩ = toricMonomial Λ Q c ⟨a, ha⟩ * toricMonomial Λ Q c ⟨b, hb⟩ := by
          have e : (⟨a + b, Q.add_mem ha hb⟩ : Q) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [e]
          unfold toricMonomial
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
        rw [h2]
        exact fun hm => (Ideal.IsPrime.mem_or_mem inferInstance hm).elim hua hub }
  have hFQ : F ≤ Q := fun q hq => hq.1
  obtain ⟨φ, hφ, hφF, hδ⟩ := exists_isFacetFunctional_dual_basis Q F hQ.2.2 hFQ t ht
    (fun a ha => by
      obtain ⟨d, f₁, f₂, h₁, h₂, hu₁, hu₂, hs⟩ := hdec a ha
      exact ⟨d, f₁, f₂, ⟨h₁, hu₁⟩, ⟨h₂, hu₂⟩, hs⟩)
    (fun m f₁ f₂ hf₁ hf₂ he => hind m f₁ f₂ hf₁.1 hf₂.1 hf₁.2 hf₂.2 he)
  exact ⟨n, t, φ, ht, hφ, fun i q hq hqu => hφF i q ⟨hq, hqu⟩, hδ, hdec⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness
