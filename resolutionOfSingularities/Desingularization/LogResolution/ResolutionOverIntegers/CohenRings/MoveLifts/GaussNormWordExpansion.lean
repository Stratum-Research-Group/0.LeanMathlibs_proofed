import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormWordLeSupOpenMoves

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {κ K : Type u} [Field κ] [Field K] [Algebra κ K]

theorem seminorm_nonneg (ζ : TiltPoint V κ K) (x : K) : 0 ≤ ζ.seminorm x := by
  unfold TiltPoint.seminorm; split_ifs <;> simp

theorem seminorm_zero (ζ : TiltPoint V κ K) : ζ.seminorm 0 = 0 := by
  unfold TiltPoint.seminorm
  rw [dif_pos ζ.R.zero_mem]
  have h0 : ζ.η ⟨0, ζ.R.zero_mem⟩ = 0 := map_zero ζ.η
  rw [h0, (fractionNorm_eq_zero_iff V 0).2 rfl]; simp

theorem seminorm_eq_v_of_residueMap_eq_algebraMap (ζ : TiltPoint V κ K) {x : K} (hx : x ∈ ζ.R) {c : O}
    (h : ζ.η ⟨x, hx⟩ = algebraMap O (FractionRing O) c) : ζ.seminorm x = V.v c := by
  unfold TiltPoint.seminorm; rw [dif_pos hx, h, fractionNorm_algebraMap]

theorem seminorm_le_one_of_residueMap_eq_algebraMap (ζ : TiltPoint V κ K) {x : K} (hx : x ∈ ζ.R) {c : O}
    (h : ζ.η ⟨x, hx⟩ = algebraMap O (FractionRing O) c) : ζ.seminorm x ≤ 1 := by
  rw [seminorm_eq_v_of_residueMap_eq_algebraMap ζ hx h]; exact_mod_cast V.le_one c

def IsIntegralOnChart (A : Subalgebra κ K) (ζ : TiltPoint V κ K) : Prop :=
  ∃ hA : A ≤ ζ.R, ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c

theorem IsIntegralOnChart.seminorm_le_one {A : Subalgebra κ K} {ζ : TiltPoint V κ K} (h : IsIntegralOnChart A ζ) {x : K} (hx : x ∈ A) :
    ζ.seminorm x ≤ 1 := by
  obtain ⟨hA, hc⟩ := h
  obtain ⟨c, hc⟩ := hc ⟨x, hx⟩
  exact seminorm_le_one_of_residueMap_eq_algebraMap ζ (hA hx) hc

noncomputable def toSeminormPoint (A : Subalgebra κ K) (ζ : TiltPoint V κ K) (h : IsIntegralOnChart A ζ) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint κ K where
  R := ζ.R
  v := ζ.seminorm
  junk x hx := by unfold TiltPoint.seminorm; rw [dif_neg hx]
  nonneg := seminorm_nonneg ζ
  one := by
    have h1 : ζ.η ⟨1, ζ.R.one_mem⟩ = algebraMap O (FractionRing O) 1 := by
      rw [map_one]; exact map_one ζ.η
    rw [seminorm_eq_v_of_residueMap_eq_algebraMap ζ ζ.R.one_mem h1, map_one]; simp
  mul x hx y hy := by
    unfold TiltPoint.seminorm
    rw [dif_pos (ζ.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
    have e : ζ.η ⟨x * y, ζ.R.mul_mem hx hy⟩ = ζ.η ⟨x, hx⟩ * ζ.η ⟨y, hy⟩ := map_mul ζ.η ⟨x, hx⟩ ⟨y, hy⟩
    rw [e, fractionNorm_mul, NNReal.coe_mul]
  add x hx y hy := by
    unfold TiltPoint.seminorm
    rw [dif_pos (ζ.R.add_mem hx hy), dif_pos hx, dif_pos hy]
    have e : ζ.η ⟨x + y, ζ.R.add_mem hx hy⟩ = ζ.η ⟨x, hx⟩ + ζ.η ⟨y, hy⟩ := map_add ζ.η ⟨x, hx⟩ ⟨y, hy⟩
    rw [e]
    exact (NNReal.coe_le_coe.2 (fractionNorm_add_le_max V _ _)).trans_eq (NNReal.coe_max _ _)
  triv c := h.seminorm_le_one (A.algebraMap_mem c)
  supp x hx := by
    unfold TiltPoint.seminorm
    rw [dif_pos hx, NNReal.coe_eq_zero, fractionNorm_eq_zero_iff]
    exact ζ.ker ⟨x, hx⟩

theorem liesOverSeminormPoint_toSeminormPoint (A : Subalgebra κ K) (ζ : TiltPoint V κ K) (h : IsIntegralOnChart A ζ) : LiesOverSeminormPoint ζ (toSeminormPoint A ζ h) :=
  ⟨rfl, fun _ => rfl⟩

theorem IsIntegralOnChart.of_isOpenMove {A : Subalgebra κ K} {q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K} {ζ ζ' : TiltPoint V κ K}
    (h : IsOpenMove V A q ζ ζ') : IsIntegralOnChart A ζ' := by
  obtain ⟨_, hA', _, a, ψ, _, _, hc⟩ := h
  refine ⟨hA', fun x => ?_⟩
  obtain ⟨c, _, hc2⟩ := hc x x.2
  exact ⟨ψ c, hc2 _⟩

def openMoveValues (V : PerfectCompleteValuation p O) (A : Subalgebra κ K) (l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)) (ζ : TiltPoint V κ K) (f : K) : Set ℝ :=
  {t | ∃ ζ', Relation.ReflTransGen (fun z z' => ∃ q ∈ l, IsOpenMove V A q z z') ζ ζ' ∧ t = ζ'.seminorm f}

theorem IsIntegralOnChart.of_reflTransGen_isOpenMove {A : Subalgebra κ K} {l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)} {ζ ζ' : TiltPoint V κ K} (h : IsIntegralOnChart A ζ)
    (hr : Relation.ReflTransGen (fun z z' => ∃ q ∈ l, IsOpenMove V A q z z') ζ ζ') : IsIntegralOnChart A ζ' := by
  induction hr with
  | refl => exact h
  | tail _ hs _ => obtain ⟨q, _, hm⟩ := hs; exact IsIntegralOnChart.of_isOpenMove hm

theorem bddAbove_openMoveValues {A : Subalgebra κ K} {l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)} {ζ : TiltPoint V κ K} (h : IsIntegralOnChart A ζ) {f : K}
    (hf : f ∈ A) : BddAbove (openMoveValues V A l ζ f) :=
  ⟨1, by rintro t ⟨ζ', hr, rfl⟩; exact (h.of_reflTransGen_isOpenMove hr).seminorm_le_one hf⟩

theorem seminorm_le_sSup_openMoveValues {A : Subalgebra κ K} {l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)} {ζ : TiltPoint V κ K} (h : IsIntegralOnChart A ζ) {f : K}
    (hf : f ∈ A) : ζ.seminorm f ≤ sSup (openMoveValues V A l ζ f) :=
  le_csSup (bddAbove_openMoveValues h hf) ⟨ζ, Relation.ReflTransGen.refl, rfl⟩

theorem sSup_openMoveValues_nonneg {A : Subalgebra κ K} {l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)} {ζ : TiltPoint V κ K} (h : IsIntegralOnChart A ζ) {f : K}
    (hf : f ∈ A) : 0 ≤ sSup (openMoveValues V A l ζ f) :=
  (seminorm_nonneg ζ f).trans (seminorm_le_sSup_openMoveValues h hf)

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem hasCoeffsIn_wordExpansion {A : Subalgebra κ K} (l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K))
    (hl : ∀ q ∈ l, ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) :
    ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f) := by
  induction l with
  | nil =>
    classical
    intro f hf d
    show coeff d (C f) ∈ (A : Set K)
    rw [coeff_C]; split_ifs
    · exact hf
    · exact A.zero_mem
  | cons q l ih =>
    intro f hf
    show ∀ d : (Fin q.N ⊕ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).σ) →₀ ℕ,
      coeff d (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion q.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f) ∈ (A : Set K)
    intro d
    rw [coeff_compExpansion]
    exact hl q (List.mem_cons.2 (Or.inl rfl)) _
      (ih (fun q' hq' => hl q' (List.mem_cons.2 (Or.inr hq'))) f hf _) _

theorem apply_coeff_le_gaussNorm {A : Subalgebra κ K} (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint κ K) (hb : ∀ x ∈ A, w.v x ≤ 1) {σ : Type}
    (F : MvPowerSeries σ K) (hF : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) F) (d : σ →₀ ℕ) :
    w.v (coeff d F) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F :=
  le_ciSup (f := fun d => w.v (coeff d F)) ⟨1, by rintro _ ⟨d, rfl⟩; exact hb _ (hF d)⟩ d

theorem reflTransGen_isOpenMove_cons {A : Subalgebra κ K} (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K) {l : List (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)}
    {ζ ζ' : TiltPoint V κ K} (hr : Relation.ReflTransGen (fun z z' => ∃ q ∈ l, IsOpenMove V A q z z') ζ ζ') :
    Relation.ReflTransGen (fun z z' => ∃ q' ∈ q :: l, IsOpenMove V A q' z z') ζ ζ' := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨q', hq', hm⟩ := hs
    exact Relation.ReflTransGen.tail ih ⟨q', List.mem_cons.2 (Or.inr hq'), hm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormWordLeSupOpenMoves
