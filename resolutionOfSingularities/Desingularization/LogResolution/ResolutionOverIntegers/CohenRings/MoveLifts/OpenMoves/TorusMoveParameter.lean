import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.MixedTaylorOpenMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

section
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem residueMap_coeff_expansion_eq (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (e : A →+* O) (hval : ∀ x : A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x (e x)) (f : A) :
    ∀ d (hd : coeff d (q.τ f) ∈ ζ.R), ζ.η ⟨coeff d (q.τ f), hd⟩ =
      algebraMap O (FractionRing O) (coeff d (MvPowerSeries.map e (expansionIn A q hco f))) := by
  intro d hd
  rw [coeff_map]
  obtain ⟨_, h2⟩ := hval (coeff d (expansionIn A q hco f))
  rw [← h2]
  exact OpenMoveValueTransport.residueMap_congr ζ _ _ (coeff_expansionIn A q hco f d).symm

theorem eq_map_expansionIn_of_residueMap_coeff_eq (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (e : A →+* O) (hval : ∀ x : A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ x (e x)) (f : A)
    (F : MvPowerSeries (Fin q.N) O)
    (hF : ∀ d (hd : coeff d (q.τ f) ∈ ζ.R), ζ.η ⟨coeff d (q.τ f), hd⟩ = algebraMap O (FractionRing O) (coeff d F)) :
    F = MvPowerSeries.map e (expansionIn A q hco f) := by
  ext d
  have hd : coeff d (q.τ f) ∈ ζ.R := (hval ⟨_, hco f f.2 d⟩).1
  apply IsFractionRing.injective O (FractionRing O)
  rw [← hF d hd, residueMap_coeff_expansion_eq A q hco ζ e hval f d hd]

theorem v_prod_one_add_pow_eq_one {N : ℕ} (par : Fin N → O) (n : Fin N → ℕ) (h : ∀ i, Vp.v (par i) < 1) :
    Vp.v (∏ i, (1 + par i) ^ n i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_pow, v_one_add_eq_one_of_v_lt_one (h i), one_pow]

end

section
variable {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem gradingIndex_injective (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) : Function.Injective I.chartGerm := by
  intro a a' h
  obtain ⟨w, -, hw⟩ := I.Xw a
  have h1 := hw a
  have h2 := hw a'
  rw [h, if_pos rfl] at h1
  rw [h1] at h2
  by_contra hne
  rw [if_neg hne] at h2
  exact one_ne_zero h2

open Classical in
noncomputable def torusMoveParam (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (u : Fin I.D.r → O) (k : Fin I.A.j) : O :=
  if hk : ∃ a, I.chartGerm a = k then u hk.choose - 1 else 0

theorem torusMoveParam_gradingIndex (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (u : Fin I.D.r → O) (a : Fin I.D.r) :
    torusMoveParam I u (I.chartGerm a) = u a - 1 := by
  have hk : ∃ b, I.chartGerm b = I.chartGerm a := ⟨a, rfl⟩
  rw [torusMoveParam, dif_pos hk, gradingIndex_injective I hk.choose_spec]

theorem v_torusMoveParam_lt_one (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (u : Fin I.D.r → O) (hu : ∀ a, Vp.v (u a - 1) < 1)
    (k : Fin I.A.j) : Vp.v (torusMoveParam I u k) < 1 := by
  unfold torusMoveParam
  split_ifs with hk
  · exact hu _
  · rw [map_zero]; exact zero_lt_one

section
variable (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (u : Fin I.D.r → O) (w : Fin I.A.j → ℤ) (o : Option (Fin I.D.r))
  (hw : ∀ a, w (I.chartGerm a) = if o = some a then 1 else 0)
include hw

theorem one_add_torusMoveParam_pow_neg_toNat_eq_one (k : Fin I.A.j) : (1 + torusMoveParam I u k) ^ (-w k).toNat = 1 := by
  unfold torusMoveParam
  split_ifs with hk
  · have ⟨a, ha⟩ := hk
    rw [show w k = w (I.chartGerm a) by rw [ha], hw a]
    split_ifs <;> simp
  · simp

theorem one_add_torusMoveParam_pow_eq_one_of_ne (k : Fin I.A.j) (hk : ∀ a, o = some a → I.chartGerm a ≠ k) : (1 + torusMoveParam I u k) ^ (w k).toNat = 1 := by
  unfold torusMoveParam
  split_ifs with hk'
  · have ⟨a, ha⟩ := hk'
    rw [show w k = w (I.chartGerm a) by rw [ha], hw a, if_neg (fun h => hk a h ha)]
    simp
  · simp

theorem one_add_torusMoveParam_pow_eq_of_eq_some (a : Fin I.D.r) (ho : o = some a) : (1 + torusMoveParam I u (I.chartGerm a)) ^ (w (I.chartGerm a)).toNat = u a := by
  rw [torusMoveParam_gradingIndex, hw a, if_pos ho]
  simp

theorem prod_one_add_torusMoveParam_pow_cast {N : ℕ} (h : N = I.A.j) :
    ∏ i : Fin N, (1 + torusMoveParam I u (Fin.cast h i)) ^ (-w (Fin.cast h i)).toNat = 1 ∧
    ∏ i : Fin N, (1 + torusMoveParam I u (Fin.cast h i)) ^ (w (Fin.cast h i)).toNat = o.elim 1 u := by
  refine ⟨Finset.prod_eq_one fun i _ => one_add_torusMoveParam_pow_neg_toNat_eq_one I u w o hw _, ?_⟩
  cases o with
  | none =>
    exact Finset.prod_eq_one fun i _ => one_add_torusMoveParam_pow_eq_one_of_ne I u w none hw _ (fun a h => by cases h)
  | some a0 =>
    rw [Finset.prod_eq_single (Fin.cast h.symm (I.chartGerm a0))]
    · simp only [Fin.cast_cast, Fin.cast_eq_self, Option.elim_some]
      exact one_add_torusMoveParam_pow_eq_of_eq_some I u w (some a0) hw a0 rfl
    · intro i _ hi
      refine one_add_torusMoveParam_pow_eq_one_of_ne I u w (some a0) hw _ (fun a ha => ?_)
      cases ha
      intro he
      apply hi
      ext; rw [he]; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
end
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves
