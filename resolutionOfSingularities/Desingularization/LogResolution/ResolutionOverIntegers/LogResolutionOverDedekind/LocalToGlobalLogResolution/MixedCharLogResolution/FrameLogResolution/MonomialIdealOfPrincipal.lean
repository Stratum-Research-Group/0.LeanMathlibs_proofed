import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialIdealOnSncOpen
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalBlowupCenter

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_self (S : Subalgebra k K) : Dominates S S := ⟨le_rfl, fun _ h => h⟩

theorem mem_spec_self (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) : S ∈ spec S :=
  hb.spec_iff.2 ⟨hS, le_rfl, fun x hx => ⟨x, hx, 1, S.one_mem, ⟨S.one_mem, one_ne_zero, by simp⟩, by simp⟩⟩

theorem adjoin_div_eq_self_of_eq_spanIn_singleton {S : Subalgebra k K} {I : Set K} {t : K} (ht : t ≠ 0) (hI : I = spanIn S {t}) :
    Algebra.adjoin k ((S : Set K) ∪ (fun f => f / t) '' I) = S := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hx
    · rw [hI] at hf
      obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 hf
      show c * t / t ∈ S
      rw [mul_div_assoc, div_self ht, mul_one]
      exact hc
  · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_normalizedBlowup_of_eq_spanIn_singleton (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {X : PointSpace k K} {J : IdealSheaf k K} {S : Subalgebra k K} (hS : S ∈ X)
    (hloc : IsLocalSubalgebra S) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S = S) {t : K} (ht : t ≠ 0) (hJ : J S = spanIn S {t}) : S ∈ normalizedBlowup X J := by
  refine ⟨S, hS, t, by rw [hJ]; exact mem_spanIn_of_mem rfl, ht, _, rfl, ?_, dominates_self S⟩
  rw [adjoin_div_eq_self_of_eq_spanIn_singleton ht hJ, hN]
  exact mem_spec_self hb hloc

theorem exists_eq_spanIn_singleton_of_mem_blowup {X : PointSpace k K} (hX : IsNormalVariety X) {M : IdealSheaf k K} (hM : IsCoherentIdeal X M) {S : Subalgebra k K}
    (hS : S ∈ X) (hloc : IsLocalSubalgebra S) (hbl : S ∈ blowup X M) : ∃ j ∈ M S, j ≠ 0 ∧ M S = spanIn S {j} := by
  obtain ⟨R, hR, j, hj, hj0, hsp, hd⟩ := hbl
  obtain rfl : S = R := eq_of_dominates_of_mem hX hloc hS hR (dominates_self S) hd
  refine ⟨j, hj, hj0, ?_⟩
  obtain ⟨T, hT⟩ := exists_eq_spanIn hX hM hS
  apply Set.Subset.antisymm
  · intro b hb
    have hbj : b / j ∈ S := le_of_mem_spec hsp (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))
    exact mem_spanIn_singleton_iff.2 ⟨b / j, hbj, by field_simp⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    rw [hT] at hj ⊢
    exact mul_mem_spanIn hc hj

theorem isMonomialIdeal_of_eq_spanIn_singleton {π J : IdealSheaf k K} {S : Subalgebra k K} {m : K} (hmS : m ∈ S) (hm0 : m ≠ 0)
    (hJ : J S = spanIn S {m}) (hrad : π S ⊆ radicalIn S {m}) : IsMonomialIdealAt π J S := by
  unfold IsMonomialIdealAt
  have hmJ : m ∈ J S := by rw [hJ]; exact mem_spanIn_of_mem rfl
  apply Set.Subset.antisymm
  · rw [hJ]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨by rw [← hJ]; exact hmJ, hmS, hm0, hrad⟩)
  · intro x hx
    exact mem_of_mem_spanIn_of_eq_spanIn hJ (Submodule.span_mono Set.inter_subset_left hx)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalBlowupCenter

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalBlowupCenter

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isMonomialIdeal_of_isPrincipalAt : NormalizedBlowupProperties.IdealMonomialOnSncOpenOfPrincipal.{u} p := by
  intro K _ _ _ h _ j0 MM NH hj0 hbl _ hMMidl hMMcos hNHo _ hprin hj0p S hS
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hv := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p
  have hSX : S ∈ h.FH.X := hNHo.1 hS
  have hloc : IsLocalSubalgebra S := (isLocalSubalgebra_and_isNormal_of_mem hb hv h.FH.var hSX).1
  have hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S = S := normalization_eq_self_of_mem hb hv h.FH.var hSX
  have hps : pullback h.FH.X h.FH.π S = h.FH.π S :=
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms.{u} p).pull_self h.FH.var h.FH.idl hSX
  obtain ⟨t, ht⟩ := hj0p S hS
  have ht0 : t ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero h.FH.var hj0.1 hSX
    rw [ht] at hf
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton_iff.1 hf
    rw [mul_zero] at hc
    exact hf0 hc
  have hSbl : S ∈ blowup h.FH.X MM := by rw [hbl]; exact mem_normalizedBlowup_of_eq_spanIn_singleton hb hSX hloc hN ht0 ht
  obtain ⟨j, hjM, hj0', hMj⟩ := exists_eq_spanIn_singleton_of_mem_blowup h.FH.var hMMidl hSX hloc hSbl
  obtain ⟨g, hg⟩ := hprin S hS
  have hgπ : h.FH.π S = spanIn S {g} := by rw [← hps]; exact hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero h.FH.var h.FH.idl hSX
    rw [hgπ] at hf
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton_iff.1 hf
    rw [mul_zero] at hc
    exact hf0 hc
  have hgm : g ∈ h.FH.π S := by rw [hgπ]; exact mem_spanIn_of_mem rfl
  have hgS : g ∈ S := isCoherentIdeal_apply_subset h.FH.var h.FH.idl hSX hgm
  have hjS : j ∈ S := isCoherentIdeal_apply_subset h.FH.var hMMidl hSX hjM
  have hJ : h.blowupCenterIdeal MM S = spanIn S {g * j} := by
    rw [blowupCenterIdeal_eq_idealMul h hMMidl hSX]
    show spanIn S {f | ∃ a ∈ h.FH.π S, ∃ b ∈ MM S, f = a * b} = _
    rw [hgπ, spanIn_mul_spanIn_singleton_eq_image hMj]
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb', rfl⟩
      rw [hMj] at hb'
      obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 hb'
      exact mem_spanIn_singleton_iff.2 ⟨c, hc, by ring⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 hx
      exact ⟨c * j, by rw [hMj]; exact mem_spanIn_singleton_iff.2 ⟨c, hc, rfl⟩, by ring⟩
  obtain ⟨-, n, hn⟩ := hMMcos S hSX hgm
  have hn' : g ^ n ∈ spanIn S {j} := by rw [← hMj]; exact mem_of_mem_spanIn_of_eq_spanIn hMj hn
  obtain ⟨e, he, hge⟩ := mem_spanIn_singleton_iff.1 hn'
  refine isMonomialIdeal_of_eq_spanIn_singleton (S.mul_mem hgS hjS) (mul_ne_zero hg0 hj0') hJ ?_
  intro x hx
  have hxg : x ∈ spanIn S {g} := by
    have hsub : {f | ∃ a ∈ pullback h.FH.X h.FH.π S, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors h.F h.D h.O h.ρ) S, f = a * b} ⊆
        ((Submodule.span S {g} : Submodule S h.KH) : Set h.KH) := by
      rintro _ ⟨a, ha, b, hb', rfl⟩
      rw [hg] at ha
      rw [mul_comm]
      exact mul_mem_spanIn hb'.1 ha
    exact Submodule.span_le.2 hsub hx
  obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton_iff.1 hxg
  refine ⟨S.mul_mem hs hgS, n + 1, mem_spanIn_singleton_iff.2 ⟨s ^ (n + 1) * e, S.mul_mem (S.pow_mem hs _) he, ?_⟩⟩
  rw [mul_pow, pow_succ g n, hge]
  ring

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
