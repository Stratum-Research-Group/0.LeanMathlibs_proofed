import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.UltrametricSeminormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompleteSeminormUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltRealization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UltrametricSeminormCompletion

theorem isAdicClosed_self {R : Type*} [CommRing R] (I : Ideal R) : NilpotentLifting.IsAdicClosed I I :=
  le_antisymm (iInf_le_of_le 1 (by rw [pow_one, sup_idem])) (le_iInf fun _ => le_sup_left)

theorem isMulUltrametricSeminorm_eq_one_of_isUnit {R : Type*} [CommRing R] (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ x, w x ≤ 1) {y : R}
    (hy : IsUnit y) : w y = 1 := by
  obtain ⟨v, hv⟩ := hy.exists_right_inv
  have h : w y * w v = 1 := by rw [← hw.2.2.1, hv, hw.2.1]
  refine le_antisymm (hw1 y) ?_
  calc (1 : ℝ≥0) = w y * w v := h.symm
    _ ≤ w y := mul_le_of_le_one_right zero_le (hw1 v)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UltrametricSeminormCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UltrametricSeminormCompletion

theorem completeSeminormIsUntiltNorm_of_seminormsRealizedByUntilts {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ)
    {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hPS : SeminormsRealizedByUntilts V κ) :
    ChartDistance.CompleteSeminormIsUntiltNorm V Λ κ red s t φ := by
  intro hB hAC hF1 R _ _ cc hpc hcomp _ _ w hw hw1 hwc
  classical
  have hT : FormalEtaleTarget p cc cc :=
    ⟨IsNoetherian.noetherian cc, hcomp, ⟨1, by rw [pow_one]; exact hpc⟩, le_rfl, isAdicClosed_self cc⟩
  let φ0 : Λ →+* R ⧸ cc := (algebraMap κ (R ⧸ cc)).comp red
  obtain ⟨f, hf, -⟩ := formalEtaleLiftExists p Λ (e + m) (Fin.append s t) (isPBasisPair_append_of_frobeniusLiftBase hB) R cc cc hT φ0
    (fun i => Function.surjInv Ideal.Quotient.mk_surjective (φ0 (Fin.append s t i)))
    (fun i => Function.surjInv_eq (f := Ideal.Quotient.mk cc) _ _)
  have hmk : ∀ a, Ideal.Quotient.mk cc (f a) = algebraMap κ (R ⧸ cc) (red a) := fun a => RingHom.congr_fun hf a
  have hft : ∀ i, f (t i) ∈ cc := by
    intro i
    have hm : t i ∈ IsLocalRing.maximalIdeal Λ := by
      rw [hB.maxl]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have h0 : red (t i) = 0 := by rw [← RingHom.mem_ker, hB.red_ker]; exact hm
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, h0, map_zero]
  let _ : Algebra Λ R := f.toAlgebra
  have hfa : ∀ a, algebraMap Λ R a = f a := fun a => rfl
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian cc
  have hG' : Ideal.span (G : Set R) = cc := hG
  obtain ⟨σ, hσ⟩ := Algebra.EssFiniteType.cond (R := κ) (S := R ⧸ cc)
  let lift : R ⧸ cc → R := Function.surjInv Ideal.Quotient.mk_surjective
  let T : Finset R := σ.image lift ∪ G
  let R0 : Subalgebra Λ R := Algebra.adjoin Λ (T : Set R)
  have : Algebra.FiniteType Λ R0 := (Subalgebra.fg_iff_finiteType R0).1 (Subalgebra.fg_adjoin_finset T)
  have hGR0 : ∀ g ∈ (G : Set R), g ∈ R0 := fun g hg =>
    Algebra.subset_adjoin (by simp only [T, Finset.coe_union]; exact Or.inr hg)
  have hσR0 : ∀ z ∈ σ, lift z ∈ R0 := fun z hz =>
    Algebra.subset_adjoin (by simp only [T, Finset.coe_union, Finset.coe_image]; exact Or.inl ⟨z, hz, rfl⟩)
  have hΛR0 : ∀ a, f a ∈ R0 := fun a => R0.algebraMap_mem a
  have himg : ∀ z ∈ Algebra.adjoin κ (σ : Set (R ⧸ cc)), ∃ a ∈ R0, Ideal.Quotient.mk cc a = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact ⟨lift z, hσR0 z hz, Function.surjInv_eq (f := Ideal.Quotient.mk cc) _ _⟩
    | algebraMap c =>
      obtain ⟨a, rfl⟩ := hB.red_surj c
      exact ⟨f a, hΛR0 a, hmk a⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, R0.add_mem ha hb, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a * b, R0.mul_mem ha hb, map_mul _ _ _⟩
  let w0 : R0 → ℝ≥0 := fun x => w x
  have hsemi : IsMulUltrametricSeminorm w0 :=
    ⟨by simpa [w0] using hw.1, by simpa [w0] using hw.2.1, fun x y => by simpa [w0] using hw.2.2.1 x y,
      fun x y => by simpa [w0] using hw.2.2.2 x y⟩
  have hp0 : w0 (p : R0) < 1 := by simpa [w0] using hwc _ hpc
  have ht0 : ∀ i, w0 (algebraMap Λ R0 (t i)) < 1 := fun i => by
    simpa [w0, hfa] using hwc _ (hft i)
  obtain ⟨ξ, η0, hξ, hη0⟩ := hPS hAC hF1 Λ red e m s t φ hB R0 w0 hsemi (fun x => hw1 x) hp0 ht0
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  let Sg : Submonoid R0 := (IsUnit.submonoid R).comap R0.val
  let L := Localization Sg
  let g0 : R0 →+* R := R0.val.toRingHom
  have hg0 : ∀ y : Sg, IsUnit (g0 y) := fun y => y.2
  have hunit : ∀ y : Sg, IsUnit (η0 y) := by
    intro y
    have h1 : untiltRingNorm V ξ (η0 y) = 1 := by rw [hη0]; exact isMulUltrametricSeminorm_eq_one_of_isUnit w hw hw1 y.2
    obtain ⟨c, hc⟩ := UntiltFieldNorm.exists_eq_mul_of_untiltRingNorm_le V ξ hN hξ 1 (η0 y) (by rw [h1, UntiltFieldNorm.untiltRingNorm_one V ξ hN hξ])
    exact isUnit_of_dvd_one ⟨c, hc⟩
  let ψ : L →+* R := IsLocalization.lift (M := Sg) (S := L) hg0
  let η1 : L →+* UntiltRing V ξ := IsLocalization.lift (M := Sg) (S := L) hunit
  have hiso : ∀ x, untiltRingNorm V ξ (η1 x) = w (ψ x) := by
    intro x
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective Sg x
    have h1 := (IsLocalization.lift_mk'_spec (S := L) hunit a (η1 (IsLocalization.mk' L a y)) y).1 rfl
    have h2 := (IsLocalization.lift_mk'_spec (S := L) hg0 a (ψ (IsLocalization.mk' L a y)) y).1 rfl
    have e1 : untiltRingNorm V ξ (η0 y) = 1 := by rw [hη0]; exact isMulUltrametricSeminorm_eq_one_of_isUnit w hw hw1 y.2
    have e2 : w (g0 y) = 1 := isMulUltrametricSeminorm_eq_one_of_isUnit w hw hw1 y.2
    have k1 := congrArg (untiltRingNorm V ξ) h1
    rw [UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ, e1, one_mul, hη0] at k1
    have k2 := congrArg w h2
    rw [hw.2.2.1, e2, one_mul] at k2
    exact k1.symm.trans k2
  have := hcomp
  have hjac := IsAdicComplete.le_jacobson_bot cc
  have h1 : ∀ r, ∃ b ∈ ψ.range, r - b ∈ cc := by
    intro r
    have := hσ
    obtain ⟨⟨a', y'⟩, hz⟩ := IsLocalization.mk'_surjective
      ((IsUnit.submonoid (R ⧸ cc)).comap (algebraMap (Algebra.adjoin κ (σ : Set (R ⧸ cc))) (R ⧸ cc)))
      (Ideal.Quotient.mk cc r)
    have hspec := IsLocalization.mk'_spec (R ⧸ cc) a' y'
    simp only at hz
    rw [hz] at hspec
    obtain ⟨a0, ha0, hA⟩ := himg _ a'.2
    obtain ⟨s0, hs0, hS⟩ := himg _ (y' : Algebra.adjoin κ (σ : Set (R ⧸ cc))).2
    have hyu : IsUnit (Ideal.Quotient.mk cc s0) := by rw [hS]; exact y'.2
    have hs0u : IsUnit s0 := isUnit_of_isUnit_mk cc hjac hyu
    let yS : Sg := ⟨⟨s0, hs0⟩, hs0u⟩
    let x : L := IsLocalization.mk' L (⟨a0, ha0⟩ : R0) yS
    have hx := (IsLocalization.lift_mk'_spec (S := L) hg0 ⟨a0, ha0⟩ (ψ x) yS).1 rfl
    change a0 = s0 * ψ x at hx
    refine ⟨ψ x, ⟨x, rfl⟩, ?_⟩
    have hq : Ideal.Quotient.mk cc ((r - ψ x) * s0) = 0 := by
      rw [sub_mul, map_sub, map_mul, hS, mul_comm (ψ x), ← hx, hA]
      exact sub_eq_zero.2 hspec
    rw [map_mul] at hq
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((IsUnit.mul_left_eq_zero hyu).1 hq)
  have hGB : ∀ g ∈ (G : Set R), g ∈ ψ.range := fun g hg =>
    ⟨algebraMap R0 L ⟨g, hGR0 g hg⟩, IsLocalization.lift_eq hg0 _⟩
  let c : ℝ≥0 := max (1 / 2) (G.sup w)
  have hc0 : 0 < c := lt_max_of_lt_left (by norm_num)
  have hc1 : c < 1 := max_lt (by norm_num) ((Finset.sup_lt_iff (by norm_num : (⊥ : ℝ≥0) < 1)).2
    fun g hg => hwc g (by rw [← hG']; exact Ideal.subset_span hg))
  have hcG : ∀ g ∈ (G : Set R), w g ≤ c := fun g hg => le_max_of_le_right (Finset.le_sup (f := w) hg)
  have hcc : ∀ x ∈ cc, w x ≤ c := fun x hx => isMulUltrametricSeminorm_le_of_mem_span w hw hw1 G c hcG x (by rw [hG']; exact hx)
  have hd : ∀ (r : R) (n : ℕ), ∃ x, w (r - ψ x) ≤ c ^ n := by
    intro r n
    obtain ⟨b, ⟨x, rfl⟩, hb⟩ := exists_sub_mem_pow_of_exists_sub_mem ψ.range cc G hG'.symm hGB h1 n r
    exact ⟨x, isMulUltrametricSeminorm_le_pow_of_mem_pow w hw hw1 cc c hcc n _ hb⟩
  obtain ⟨η, hη⟩ := exists_ringHom_untiltRingNorm_eq_of_dense V hξ ψ η1 w hw hw1 hiso hc0 hc1 hd
  exact ⟨ξ, η, hξ, hη⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
