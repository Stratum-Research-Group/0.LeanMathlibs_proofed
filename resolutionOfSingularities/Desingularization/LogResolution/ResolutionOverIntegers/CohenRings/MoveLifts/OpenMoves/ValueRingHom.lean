import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.PullbackComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ResidueValueOnBall

variable {Vp : PerfectCompleteValuation p O}

theorem eq_of_hasValue {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f : K} {c c' : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c') : c = c' := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  apply IsFractionRing.injective O (FractionRing O)
  rw [← e1, ← e2]

theorem hasValue_add {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f g : K} {c d : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ g d) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f + g) (c + d) := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  refine ⟨ζ.R.add_mem h1 h2, ?_⟩
  have : (⟨f + g, ζ.R.add_mem h1 h2⟩ : ζ.R) = ⟨f, h1⟩ + ⟨g, h2⟩ := rfl
  rw [this, map_add, e1, e2, map_add]

theorem hasValue_mul {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f g : K} {c d : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ g d) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f * g) (c * d) := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  refine ⟨ζ.R.mul_mem h1 h2, ?_⟩
  have : (⟨f * g, ζ.R.mul_mem h1 h2⟩ : ζ.R) = ⟨f, h1⟩ * ⟨g, h2⟩ := rfl
  rw [this, map_mul, e1, e2, map_mul]

theorem hasValue_one {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ 1 1 := by
  refine ⟨ζ.R.one_mem, ?_⟩
  have : (⟨1, ζ.R.one_mem⟩ : ζ.R) = 1 := rfl
  rw [this, map_one, map_one]

theorem hasValue_zero {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ 0 0 := by
  refine ⟨ζ.R.zero_mem, ?_⟩
  have : (⟨0, ζ.R.zero_mem⟩ : ζ.R) = 0 := rfl
  rw [this, map_zero, map_zero]

noncomputable def valueRingHom {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) : A →+* O where
  toFun a := (h a).choose
  map_one' := eq_of_hasValue (h 1).choose_spec (hasValue_one ζ)
  map_mul' a b := eq_of_hasValue (h (a * b)).choose_spec (hasValue_mul (h a).choose_spec (h b).choose_spec)
  map_zero' := eq_of_hasValue (h 0).choose_spec (hasValue_zero ζ)
  map_add' a b := eq_of_hasValue (h (a + b)).choose_spec (hasValue_add (h a).choose_spec (h b).choose_spec)

theorem hasValue_valueRingHom {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (a : A) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a (valueRingHom ζ A h a) :=
  (h a).choose_spec

theorem valueRingHom_eq {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (a : A) {c : O} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) :
    valueRingHom ζ A h a = c :=
  eq_of_hasValue (hasValue_valueRingHom ζ A h a) hc

section
variable {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem spec_zariskiChart_subset (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (i : I.D.ι) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (I.zc i).A ⊆ V := by
  intro R hR
  have h2 := (I.zc i).sub hR
  rw [I.FV_X] at h2
  exact h2

theorem frame_pullback_eq (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (R : Subalgebra Λ KV) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback I.FV.X I.FV.π R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback V (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R := by
  rw [I.FV_X, I.FV_π]

noncomputable def restrictedZariskiChart (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (i : I.D.ι) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart (Λ := Λ) (K := KV) p (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) V where
  n := (I.zc i).n
  S := (I.zc i).S
  instCommRing := (I.zc i).instCommRing
  C := (I.zc i).C
  A := (I.zc i).A
  chart := (I.zc i).chart
  sub := spec_zariskiChart_subset I i
  xA := (I.zc i).xA
  fch := (I.zc i).fch
  hx := (I.zc i).hx
  pi := by
    intro R hR
    rw [← pullbackPullbackEq Λ KV F.X V F.π R (spec_zariskiChart_subset I i hR), ← frame_pullback_eq I R]
    exact (I.zc i).pi R hR

theorem isSeparatedSpace (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := by
  have h := I.FV.var.2
  rw [I.FV_X] at h
  exact h

end

theorem congMod_of_reductionEq {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ)
    (j j' : S →+* WittVector p O) (τ₀ ξ : Fin n → O) (ξe : Fin r' → O) (ϖ'' : O)
    (ρ ρ' : TorsorAlgebra p C J r' →+* O ⧸ Ideal.span {admissibleMonomial C ξ}) (hJ : J ⊆ C.xs) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀)
    (hR : IsReductionOnTorsorAlgebra C J j ξ ξe (admissibleMonomial C ξ) ρ) (hR' : IsReductionOnTorsorAlgebra C J j' ξ ξe (admissibleMonomial C ξ) ρ')
    (hE : ReductionEq C j j' ϖ'') : CongMod ϖ'' ρ ρ' := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  set N : Ideal (O ⧸ Ideal.span {admissibleMonomial C ξ}) :=
    Ideal.map (Ideal.Quotient.mk (Ideal.span {admissibleMonomial C ξ})) (Ideal.span {ϖ''}) with hN
  have hmem : ∀ a a' : O, a - a' ∈ Ideal.span {ϖ''} →
      (Ideal.Quotient.mk N) (Ideal.Quotient.mk _ a) = (Ideal.Quotient.mk N) (Ideal.Quotient.mk _ a') := by
    intro a a' h
    rw [Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem _ h
  have key : (Ideal.Quotient.mk N).comp ρ = (Ideal.Quotient.mk N).comp ρ' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (torsorDenominator p C J r'))
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h1 := hR.1 s
      have h2 := hR'.1 s
      simp only [RingHom.comp_apply]
      rw [h1, h2]
      apply hmem
      have h := (Ideal.span {ϖ''}).neg_mem (hE.1 s)
      simpa using h
    · rintro (i | e)
      · obtain ⟨l, hl, hρl⟩ := hR.2.1 i
        obtain ⟨l', hl', hρl'⟩ := hR'.2.1 i
        show (Ideal.Quotient.mk N) (ρ (torsorVar p C J r' (Sum.inl i))) =
          (Ideal.Quotient.mk N) (ρ' (torsorVar p C J r' (Sum.inl i)))
        rw [hρl, hρl']
        apply hmem
        have hxs : i.1 ∈ C.xs := hJ i.2
        obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (hE.2 i.1 hxs)
        have hx : WittVector.constantCoeff (j (C.coord i.1)) ≠ 0 := by
          obtain ⟨w, hw, hjw⟩ := hL.1 i.1 hxs
          have hτ : τ₀ i.1 ≠ 0 := by
            intro h0
            apply hL.2.1
            apply Finset.prod_eq_zero (Finset.mem_univ i.1)
            rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp (C.α_pos i.1 hxs))]
          rw [hjw, map_mul]
          refine mul_ne_zero ?_ (hw.map _).ne_zero
          simpa [WittVector.constantCoeff_apply] using hτ
        refine Ideal.mem_span_singleton'.mpr ⟨l' * m, mul_right_cancel₀ hx ?_⟩
        linear_combination hl' - hl + l' * hm
      · show (Ideal.Quotient.mk N) (ρ (torsorVar p C J r' (Sum.inr e))) =
          (Ideal.Quotient.mk N) (ρ' (torsorVar p C J r' (Sum.inr e)))
        rw [hR.2.2 e, hR'.2.2 e]
  intro e
  have h := congrArg (fun f => f e) key
  simp only [RingHom.comp_apply] at h
  rw [Ideal.Quotient.eq, hN] at h
  obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
  exact ⟨y, hye, hy⟩

end ResidueValueOnBall

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
