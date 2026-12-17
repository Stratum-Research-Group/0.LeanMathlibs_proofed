import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace VanishingOfSmallSum

theorem eq_zero_of_sum_lt_one {N : ℕ} (d : Fin N →₀ ℕ) (h : ∑ i, d i < 1) : d = 0 := by
  ext i
  have hz : ∑ i, d i = 0 := by omega
  have hi := (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ i)
  simpa using hi

end VanishingOfSmallSum

theorem exists_lt_one_bound_value_sub_of_isOpenMove (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (A : Subalgebra kb K)
    (q : LocalPresentation kb K) (ζ ζ' : TiltPoint Vp kb K) (T : K) (hmove : IsOpenMove Vp A q ζ ζ') (hInt : ∀ x ∈ A, ∃ c : O, HasValue Vp ζ x c) :
    ∃ b : O, Vp.v b < 1 ∧ ∀ f ∈ A, CoeffsCongrMod A T (q.τ f) f → ∀ c c' t : O, HasValue Vp ζ f c → HasValue Vp ζ' f c' →
      HasValue Vp ζ T t → ∃ d : O, c' - c = t * d ∧ Vp.v d ≤ Vp.v b := by
  obtain ⟨hAR, hAR', hcoef, a, ψ, ha, hev, hc⟩ := hmove
  have hinj := IsFractionRing.injective O (FractionRing O)
  obtain ⟨b, hb1, hb⟩ : ∃ b : O, Vp.v b < 1 ∧ (Finset.univ.sup fun i => Vp.v (a i)) ≤ Vp.v b := by
    rcases isEmpty_or_nonempty (Fin q.N) with h | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => Vp.v (a i)
      exact ⟨a i, ha i, hi.le⟩
  refine ⟨b, hb1, ?_⟩
  intro f hfA hmod c c' t ⟨hf, hfc⟩ ⟨hf', hfc'⟩ ⟨hT, hTt⟩
  obtain ⟨cf, hcv, hψ⟩ := hc f hfA
  have h0 : coeff 0 cf = c := by
    apply hinj
    have hm : coeff 0 (q.τ f) ∈ ζ.R := hAR (hcoef f hfA 0)
    have e : coeff 0 (q.τ f) = f := by rw [coeff_zero_eq_constantCoeff_apply, q.id0]
    rw [← hcv 0 hm, ← hfc, show (⟨coeff 0 (q.τ f), hm⟩ : ζ.R) = ⟨f, hf⟩ from Subtype.ext e]
  have hex : ∀ d, d ≠ 0 → ∃ g : O, coeff d cf = t * g := by
    intro d hd
    have h1 := hmod d
    rw [map_sub, coeff_C, if_neg hd, sub_zero] at h1
    simp only [Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn, SetLike.mem_coe] at h1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨g, hgs, hg⟩ := hInt s s.2
    refine ⟨g, ?_⟩
    apply hinj
    have hm : coeff d (q.τ f) ∈ ζ.R := hAR (hcoef f hfA d)
    rw [← hcv d hm, map_mul, ← hTt, ← hg, ← map_mul]
    congr 1
    apply Subtype.ext
    show coeff d (q.τ f) = T * (s : K)
    rw [← hs, Subalgebra.smul_def, smul_eq_mul, mul_comm]
  choose! g hg using hex
  let G : MvPowerSeries (Fin q.N) O := fun d => if d = 0 then 0 else g d
  have hGc : ∀ d, coeff d G = if d = 0 then 0 else g d := fun d => rfl
  have hcf : cf = C c + C t * G := by
    ext d
    rw [map_add, coeff_C_mul, coeff_C, hGc]
    by_cases hd : d = 0
    · subst hd
      simp [h0]
    · simp [hd, hg d hd]
  have hc' : c' = ψ cf := hinj (by rw [← hfc', hψ hf'])
  refine ⟨ψ G, ?_, ?_⟩
  · rw [hc', hcf, map_add, map_mul, hev.2.1, hev.2.1]
    ring
  · have hle := hev.2.2 1 G (fun d hd => by rw [hGc, if_pos (VanishingOfSmallSum.eq_zero_of_sum_lt_one d hd)])
    exact le_trans (by simpa using hle) hb

theorem openMove_of_perfectCompleteValuation (Vp : PerfectCompleteValuation p O) : OpenMoveChangeDvdRadius Vp := fun _ _ _ _ _ A q ζ ζ' T _ hm hI =>
  let ⟨b, h1, h2⟩ := exists_lt_one_bound_value_sub_of_isOpenMove Vp A q ζ ζ' T hm hI
  ⟨Vp.v b, h1, h2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
