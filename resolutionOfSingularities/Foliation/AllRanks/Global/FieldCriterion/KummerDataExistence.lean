import Foliation.AllRanks.Global.FieldCriterion.KummerSystemUnconditional
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria
import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem exists_kumData_near_mem_nbl (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {R' : Subalgebra k K} (hR' : R' ∈ normalizedBlowup V af) :
    ∃ (A : Subalgebra k K) (h : Fin La.length → K) (A' : Subalgebra k K) (m : Fin Mb.length → K),
      IsTrivializedAffine V La A h ∧ InvariantIdeals.IsFoliationGood K F (frameKummerChart ff A La h) (piGens K X π A) ∧
      IsAffineChart A' ∧ spec A' ⊆ normalizedBlowup V af ∧ A ≤ A' ∧
      (∀ c', m c' ≠ 0 ∧ ∀ R ∈ spec A', Mb.divisor c' R = spanIn R {m c'}) ∧ R' ∈ spec A' := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨R₀, hR₀V, -, -, -, -, -, -, hd⟩ := id hR'
  have hb : ListedPieceLocallyGoodCover K F X π := exists_good_trivialisedAffine_of_isListedPiece K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine
  obtain ⟨A, h, hTA, hR₀A, hgc⟩ := hb h0 ff V La hD.1 R₀ hR₀V
  obtain ⟨A₁, m, hTA₁, hR'A₁⟩ := exists_trivialisedAffine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) ff hD.2.2.2.1 hR'
  have hAR' : A ≤ R' := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hR₀A).trans hd.1
  obtain ⟨s, hs, hsU, hAs⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_le_away_of_fg hR'A₁ hTA.1.1 hAR'
  obtain ⟨hA₂, hspec⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hTA₁.1 hs hsU.2.1
  have hsub : spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₁ s) ⊆ spec A₁ := by rw [hspec]; exact fun R hR => hR.1
  refine ⟨A, h, Desingularization.SemistableReduction.BirationalAlgebra.away A₁ s, m, hTA, hgc.2, hA₂, hsub.trans hTA₁.2.1, hAs,
    fun c' => ⟨(hTA₁.2.2 c').1, fun R hR => (hTA₁.2.2 c').2 R (hsub hR)⟩, ?_⟩
  rw [hspec]; exact ⟨hR'A₁, hsU⟩

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E)

theorem exists_prime_liesOver_of_isIntegral {A C : Subalgebra k E} (hAC : A ≤ C) (hint : ∀ y ∈ C, IsIntegral A y)
    (q : Ideal A) (hq : q.IsPrime) :
    ∃ Q : Ideal C, Q.IsPrime ∧ ∀ a : A, (⟨a, hAC a.2⟩ : C) ∈ Q ↔ a ∈ q := by
  letI : Algebra A C := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral A C := ⟨fun y => by
    have h1 : IsIntegral A (y : E) := hint y y.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A C E) (fun a b hab => Subtype.ext hab)).1 h1⟩
  have hker : (⊥ : Ideal C).comap (algebraMap A C) ≤ q := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have : (a : E) = 0 := congrArg Subtype.val ha
    rw [show a = 0 from Subtype.ext this]; exact zero_mem _
  haveI := hq
  obtain ⟨Q, -, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q ⊥ hker
  refine ⟨Q, hQ, fun a => ?_⟩
  rw [← hQq, Ideal.mem_comap]
  exact Iff.rfl

theorem liesOver_of_trace' {A₀ : Subalgebra k K} {p₀ : Ideal A₀} (hp₀ : p₀.IsPrime) {B : Subalgebra k E}
    {Q : Ideal B} (hQ : Q.IsPrime) (hAB : Statement.mapToExtension K A₀ ≤ B)
    (htr : ∀ b : K, b ∈ A₀ → ((b : E) ∈ Stages.idealSet Q ↔ b ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A₀ p₀))) :
    Stages.LiesOverPoint K B Q (Desingularization.LogRegularModels.localizationAt A₀ p₀) := by
  have hunit : ∀ s : A₀, s ∉ p₀ → ((s : K) : E) ∉ Stages.idealSet Q := by
    intro s hs h
    have hN := (htr s s.2).1 h
    exact hN.2 ⟨InvariantIdeals.self_le_localizationAt A₀ p₀ s.2, InvariantIdeals.coe_ne_zero_of_not_mem hs, InvariantIdeals.inv_mem_localizationAt_of_not_mem s hs⟩
  have hinB : ∀ s : A₀, ((s : K) : E) ∈ B := fun s => hAB ⟨s, s.2, rfl⟩
  have hnQ : ∀ s : A₀, s ∉ p₀ → (⟨((s : K) : E), hinB s⟩ : B) ∉ Q := fun s hs hm => hunit s hs ⟨_, hm, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, s, hs, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp₀).1 hx
    show K.val ((a : K) / s) ∈ Desingularization.LogRegularModels.localizationAt B Q
    rw [map_div₀, div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt B Q).mul_mem (InvariantIdeals.self_le_localizationAt B Q (hinB a)) (InvariantIdeals.inv_mem_localizationAt_of_not_mem _ (hnQ s hs))
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    have hxN : x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A₀ p₀) := by
      refine ⟨hx, fun hU => hxU ⟨⟨x, hx, rfl⟩, (map_ne_zero K.val).2 hU.2.1, ⟨x⁻¹, hU.2.2, map_inv₀ K.val x⟩⟩⟩
    obtain ⟨a, s, ha, hs, rfl⟩ := exists_eq_div_of_mem_nonUnits_localizationAt hp₀ hxN
    have haN : (a : K) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A₀ p₀) := by
      have := div_mem_nonUnits_localizationAt hp₀ ha (show (1 : A₀) ∉ p₀ from fun h => hp₀.ne_top ((Ideal.eq_top_iff_one p₀).2 h))
      simpa using this
    obtain ⟨y, hyQ, hyE⟩ := (htr a a.2).2 haN
    have hy : y = ⟨((a : K) : E), hinB a⟩ := Subtype.ext hyE
    rw [hy] at hyQ
    show K.val ((a : K) / s) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q)
    rw [map_div₀]
    exact div_mem_nonUnits_localizationAt hQ (a := ⟨((a : K) : E), hinB a⟩) (b := ⟨((s : K) : E), hinB s⟩) hyQ (hnQ s hs)

theorem exists_prime_liesOver_of_mem_spec {A' : Subalgebra k K} {C : Subalgebra k E} (hAC : Statement.mapToExtension K A' ≤ C)
    (hint : ∀ y ∈ C, IsIntegral (Statement.mapToExtension K A') y) {R : Subalgebra k K} (hR : R ∈ spec A') :
    ∃ Q : Ideal C, Q.IsPrime ∧ Stages.LiesOverPoint K C Q R := by
  obtain ⟨p, hp, rfl⟩ := hR
  let φ : A' ≃ₐ[k] Statement.mapToExtension K A' := Subalgebra.equivMapOfInjective A' K.val K.val.injective
  let pE : Ideal (Statement.mapToExtension K A') := p.map φ
  have hmem : ∀ b : A', φ b ∈ pE ↔ b ∈ p := by
    intro b
    constructor
    · intro hb
      have : (φ.symm (φ b)) ∈ pE.map (φ.symm : Statement.mapToExtension K A' →+* A') := Ideal.mem_map_of_mem _ hb
      rw [AlgEquiv.symm_apply_apply] at this
      have hpE : pE.map (φ.symm : Statement.mapToExtension K A' →+* A') = p := by
        show (p.map (φ : A' →+* Statement.mapToExtension K A')).map (φ.symm : Statement.mapToExtension K A' →+* A') = p
        rw [Ideal.map_map]
        have : ((φ.symm : Statement.mapToExtension K A' →+* A').comp (φ : A' →+* Statement.mapToExtension K A')) = RingHom.id A' := by
          ext x; simp
        rw [this, Ideal.map_id]
      rwa [hpE] at this
    · intro hb; exact Ideal.mem_map_of_mem _ hb
  have hpEp : pE.IsPrime := Ideal.map_isPrime_of_equiv φ
  obtain ⟨Q, hQ, hQq⟩ := exists_prime_liesOver_of_isIntegral hAC hint pE hpEp
  refine ⟨Q, hQ, liesOver_of_trace' K hp hQ hAC (fun b hb => ?_)⟩
  have hφb : ((φ ⟨b, hb⟩ : Statement.mapToExtension K A') : E) = ((b : K) : E) := rfl
  constructor
  · rintro ⟨y, hyQ, hyb⟩
    have hy : y = ⟨((φ ⟨b, hb⟩ : Statement.mapToExtension K A') : E), hAC (φ ⟨b, hb⟩).2⟩ := Subtype.ext (by rw [hyb]; exact hφb.symm)
    rw [hy] at hyQ
    have h1 : φ ⟨b, hb⟩ ∈ pE := (hQq (φ ⟨b, hb⟩)).1 hyQ
    have h2 : (⟨b, hb⟩ : A') ∈ p := (hmem _).1 h1
    have := div_mem_nonUnits_localizationAt hp h2 (show (1 : A') ∉ p from fun h1 => hp.ne_top ((Ideal.eq_top_iff_one _).2 h1))
    simpa using this
  · intro hN
    have h2 : (⟨b, hb⟩ : A') ∈ p := by
      by_contra hnp
      exact hN.2 ⟨hN.1, fun h0 => hnp (by rw [show (⟨b, hb⟩ : A') = 0 from Subtype.ext h0]; exact p.zero_mem),
        InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨b, hb⟩ : A') hnp⟩
    have h1 : φ ⟨b, hb⟩ ∈ pE := (hmem _).2 h2
    exact ⟨_, (hQq (φ ⟨b, hb⟩)).2 h1, hφb⟩

end Foliation.AllRanks.Global.FieldCriterion
