import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceGluing
import Foliation.Compat.Algebra.AwayLocalization

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isUnitIn_quotient_of_spanIn_eq {R : Subalgebra k K} {g h : K} (hg : g ≠ 0) (hh : h ≠ 0)
    (he : spanIn R {g} = spanIn R {h}) : IsUnitIn R (h / g) := by
  have h1 : h ∈ spanIn R {g} := by
    rw [he]; exact Submodule.subset_span rfl
  have h2 : g ∈ spanIn R {h} := by
    rw [← he]; exact Submodule.subset_span rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
  have ea : h / g = (a : K) := by
    rw [← ha, Subalgebra.smul_def, smul_eq_mul]; field_simp
  have eb : (h / g)⁻¹ = (b : K) := by
    rw [inv_div, ← hb, Subalgebra.smul_def, smul_eq_mul]; field_simp
  exact ⟨ea ▸ a.2, div_ne_zero hh hg, eb ▸ b.2⟩

theorem spanIn_mul_isUnitIn {R : Subalgebra k K} {u g : K} (hu : IsUnitIn R u) :
    spanIn R {u * g} = spanIn R {g} := by
  apply le_antisymm
  · have hmem : u * g ∈ (Submodule.span R {g} : Set K) := by
      have : u * g = (⟨u, hu.1⟩ : R) • g := by rw [Subalgebra.smul_def]; rfl
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hsub : Submodule.span R {u * g} ≤ Submodule.span R {g} :=
      Submodule.span_le.2 (Set.singleton_subset_iff.2 hmem)
    exact fun z hz => hsub hz
  · have hmem : g ∈ (Submodule.span R {u * g} : Set K) := by
      have : g = (⟨u⁻¹, hu.2.2⟩ : R) • (u * g) := by
        rw [Subalgebra.smul_def]; show g = u⁻¹ * (u * g); rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
      have h2 : (⟨u⁻¹, hu.2.2⟩ : R) • (u * g) ∈ (Submodule.span R {u * g} : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      rwa [← this] at h2
    have hsub : Submodule.span R {g} ≤ Submodule.span R {u * g} :=
      Submodule.span_le.2 (Set.singleton_subset_iff.2 hmem)
    exact fun z hz => hsub hz

theorem exists_trivAffine_of_localEq (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {Sg : Model k K}
    {La : DivisorList k K} (hL : IsFrameList ff Sg La) {x : Subalgebra k K} (hx : x ∈ Sg) {h : Fin La.length → K}
    (hloc : IsLocalEquationsAt La x h) : ∃ A : Subalgebra k K, IsTrivializedAffine Sg La A h ∧ x ∈ spec A := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨A, g, hAg, hxA⟩ := exists_trivialisedAffine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) ff hL hx

  have hu : ∀ a, IsUnitIn x (h a / g a) := fun a =>
    isUnitIn_quotient_of_spanIn_eq (hAg.2.2 a).1 (hloc a).1 (((hAg.2.2 a).2 x hxA).symm.trans (hloc a).2)
  let T : Set K := Set.range (fun a => h a / g a) ∪ Set.range (fun a => (h a / g a)⁻¹)
  have hT : T.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hTx : T ⊆ x := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (hu a).1
    · exact (hu a).2.2
  obtain ⟨f, hfA, hfx, hTf⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isUnitIn_subset_away hxA hT hTx
  have hsp := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hAg.1 hfA hfx.2.1).2
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A f, ⟨((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hAg.1 hfA hfx.2.1).1,
    fun R hR => hAg.2.1 (spec_away_le hAg.1 hfA hfx.2.1 hR), fun a => ⟨(hloc a).1, fun R hR => ?_⟩⟩, ?_⟩
  · have hR' := hR
    rw [hsp] at hR'
    obtain ⟨q, hq, rfl⟩ := hR
    have hle : Desingularization.SemistableReduction.BirationalAlgebra.away A f ≤ Desingularization.LogRegularModels.localizationAt (Desingularization.SemistableReduction.BirationalAlgebra.away A f) q := fun _ hy => Algebra.subset_adjoin (Or.inl hy)
    have hU : IsUnitIn (Desingularization.LogRegularModels.localizationAt (Desingularization.SemistableReduction.BirationalAlgebra.away A f) q) (h a / g a) :=
      ⟨hle (hTf (Or.inl ⟨a, rfl⟩)), div_ne_zero (hloc a).1 (hAg.2.2 a).1, hle (hTf (Or.inr ⟨a, rfl⟩))⟩
    rw [(hAg.2.2 a).2 _ hR'.1]
    have : h a = (h a / g a) * g a := by field_simp [(hAg.2.2 a).1]
    rw [this, spanIn_mul_isUnitIn hU]
  · rw [hsp]; exact ⟨hxA, hfx⟩

section Chart

variable (K F X π)

def FieldCriterionOnCharts : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Sg : Model k K) (La : DivisorList k K), IsFrameList ff Sg La →
    ∀ x : Subalgebra k K, IsClosedPointIn Sg x → ∀ (A : Subalgebra k K) (h : Fin La.length → K),
    IsTrivializedAffine Sg La A h → x ∈ spec A →
    (∃ N : InvariantIdeals.EtaleNeighborhood K Sg, N.LiesOver x ∧ ∃ Bx : Subalgebra k E,
        InvariantIdeals.IsGoodAdmissibleCover K F N.etaleRing Bx (piGens K X π N.piece) ∧
        InvariantIdeals.fractionFieldIn Bx ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff La h) →
    ∃ f ∈ A, IsUnitIn x f ∧
      InvariantIdeals.IsFoliationGood K F (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f))

theorem kummerChartGoodOfHenselianCover_of_fieldCriterionOnCharts (hC : FieldCriterionOnCharts K F X π) : KummerChartGoodOfHenselianCover K F X π := by
  intro hS ff Sg La hL x hx h hloc hN
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨A, hA, hxA⟩ := exists_trivAffine_of_localEq hS ff hL hx.1 hloc
  obtain ⟨f, hfA, hfx, hgood⟩ := hC hS ff Sg La hL x hx A h hA hxA hN
  have hsp := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hA.1 hfA hfx.2.1).2
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A f, isTrivializedAffine_away_of_subset hA hfA hfx.2.1
    (fun R hR => hA.2.1 (spec_away_le hA.1 hfA hfx.2.1 hR))
    (fun a R hR => (hA.2.2 a).2 R (spec_away_le hA.1 hfA hfx.2.1 hR)), ?_, hgood⟩
  rw [hsp]; exact ⟨hxA, hfx⟩

end Chart

end Foliation.AllRanks.Global.FieldCriterion
