import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.EssentiallyFiniteTypeCenter
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κ : Subfield Ω} {K : IntermediateField k Ω}

abbrev adjoinOverGround (κ : Subfield Ω) (K : IntermediateField k Ω) : IntermediateField κ Ω := adjoin κ (K : Set Ω)

theorem abhyankarInequality_of_isTrivialOn {κ' : Type u} [Field κ'] [Algebra κ' Ω] (hw : Henselization.IsTrivialOn κ' Ω (normValuation Ω)) : LocalMonomialization.AbhyankarInequality κ' Ω (normValuation Ω) := by
  intro K hK _
  obtain ⟨n, hn⟩ := Henselization.AbhyankarIndependence.exists_trdeg_eq_nat K
  obtain ⟨x, hx⟩ := Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_restrict hw K
  obtain ⟨W, hW⟩ := Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hw K
  refine ⟨(Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw K).1, (Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw K).2, ?_⟩
  rw [hn]
  exact_mod_cast Henselization.AbhyankarIndependence.add_le_trdeg hn hx hW

theorem mem_adjoinOverGround_iff (h : IsSmallFiniteTypeOverGround κ K) (f : Ω) : f ∈ adjoinOverGround κ K ↔ f ∈ K := mem_adjoin_subfield_iff_mem h.mem_of_mem_ground f

theorem isTrivialOn_of_isSmallFiniteTypeOverGround (h : IsSmallFiniteTypeOverGround κ K) : Henselization.IsTrivialOn κ Ω (normValuation Ω) := LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.valuation_algebraMap_eq_one_of_isAffineModel h.1.choose_spec

theorem adjoinOverGround_eq_overGround (h : IsSmallFiniteTypeOverGround κ K) : adjoinOverGround κ K = LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround κ K h.mem_of_mem_ground := by
  ext f; exact mem_adjoinOverGround_iff h f

theorem essFiniteType_adjoinOverGround [Desingularization.LogResolution.IsPerfectPrimeField k] (h : IsSmallFiniteTypeOverGround κ K) : Algebra.EssFiniteType κ (adjoinOverGround κ K) := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  rw [adjoinOverGround_eq_overGround h]; exact LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.essFiniteType_overGround hk h.1.choose_spec

theorem rationalRank_adjoinOverGround (h : IsSmallFiniteTypeOverGround κ K) : Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinOverGround κ K)) = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) :=
  LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials.rationalRank_restrict_eq_of_coe_eq (Set.ext (mem_adjoinOverGround_iff h))

theorem le_rationalRank_of_multiplicativelyIndependentValues [Desingularization.LogResolution.IsPerfectPrimeField k] (h : IsSmallFiniteTypeOverGround κ K) {m : ℕ} {x : Fin m → Ω} (hx : ∀ i, x i ∈ K) (hv : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) x) :
    m ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) := by
  rw [← rationalRank_adjoinOverGround h]
  exact le_rationalRank (isTrivialOn_of_isSmallFiniteTypeOverGround h) (abhyankarInequality_of_isTrivialOn (isTrivialOn_of_isSmallFiniteTypeOverGround h)) (essFiniteType_adjoinOverGround h) (fun i => (mem_adjoinOverGround_iff h _).2 (hx i)) hv

theorem exists_multiplicativelyIndependentValues_norm_lt_one [Desingularization.LogResolution.IsPerfectPrimeField k] (h : IsSmallFiniteTypeOverGround κ K) :
    ∃ x : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K)) → Ω, (∀ i, x i ∈ K ∧ normValuation Ω (x i) < 1) ∧ Desingularization.MultiplicativelyIndependentValues (normValuation Ω) x := by
  rw [← rationalRank_adjoinOverGround h]
  obtain ⟨x, h1, h2⟩ := exists_multiplicativelyIndependentValues (isTrivialOn_of_isSmallFiniteTypeOverGround h) (abhyankarInequality_of_isTrivialOn (isTrivialOn_of_isSmallFiniteTypeOverGround h)) (essFiniteType_adjoinOverGround h)
  exact ⟨x, fun i => ⟨(mem_adjoinOverGround_iff h _).1 (h1 i).1, (h1 i).2⟩, h2⟩

open Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues in
theorem logValue_mem_span_of_multiplicativelyIndependentValues [Desingularization.LogResolution.IsPerfectPrimeField k] (h : IsSmallFiniteTypeOverGround κ K) {r : ℕ} (hr : r = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K)) {x0 : Fin r → Ω}
    (hx0K : ∀ i, x0 i ∈ K) (hx0 : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) x0) {f : Ω} (hf : f ∈ K) (h0 : f ≠ 0) :
    logValue (normValuation Ω) f ∈ Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) (x0 i)) := by
  rw [← rationalRank_adjoinOverGround h] at hr; subst hr
  exact logValue_mem_span (isTrivialOn_of_isSmallFiniteTypeOverGround h) (abhyankarInequality_of_isTrivialOn (isTrivialOn_of_isSmallFiniteTypeOverGround h)) (essFiniteType_adjoinOverGround h) (fun i => (mem_adjoinOverGround_iff h _).2 (hx0K i)) hx0 ((mem_adjoinOverGround_iff h _).2 hf) h0

theorem exists_algebraicIndependentResidues_mem_centerRing [Desingularization.LogResolution.IsPerfectPrimeField k] (h : IsSmallFiniteTypeOverGround κ K) {C : ValuationChart (normValuation Ω) K} (hC : C.IsCenterOfFiniteType κ) :
    ∃ W : Fin (Desingularization.residueTrdeg κ (Desingularization.restrict (normValuation Ω) (adjoinOverGround κ K))) → Ω, (∀ l, W l ∈ C.R) ∧ Desingularization.AlgebraicIndependentResidues κ (normValuation Ω) W := by
  have := essFiniteType_adjoinOverGround h
  let R : Subalgebra κ (adjoinOverGround κ K) :=
    { C.R.toSubring.comap ((adjoinOverGround κ K).val : adjoinOverGround κ K →+* Ω) with algebraMap_mem' := fun c => mem_centerRing_of_isCenterOfFiniteType hC c c.2 }
  have hR : ∀ f : adjoinOverGround κ K, f ∈ R ↔ (f : Ω) ∈ C.R := fun f => Iff.rfl
  obtain ⟨W, h1, h2⟩ := LocalUniformizationCharts.LocalUniformizationCharts.ResidueIndependence.exists_algebraicIndependentResidues_of_integral (w := Desingularization.restrict (normValuation Ω) (adjoinOverGround κ K)) (R := R) (fun c hc => isTrivialOn_of_isSmallFiniteTypeOverGround h c hc)
    (fun f hf => C.valuation_le_one hf) (fun f hf h1 => C.inv_mem hf h1) (fun f hf => by
      obtain ⟨G, hm, hc, hlt⟩ := C.res_int f ((mem_adjoinOverGround_iff h _).1 f.2) hf
      have hl : G ∈ Polynomial.lifts ((adjoinOverGround κ K).val : adjoinOverGround κ K →+* Ω) :=
        (Polynomial.lifts_iff_coeff_lifts G).2 fun i => ⟨⟨_, (mem_adjoinOverGround_iff h _).2 (C.mem_of_mem_centerRing (hc i))⟩, rfl⟩
      obtain ⟨G', hG', -, hm'⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
      refine ⟨G', hm', fun i => ?_, ?_⟩
      · have := hc i
        rw [← hG', Polynomial.coeff_map] at this; exact this
      · show normValuation Ω ((adjoinOverGround κ K).val (G'.eval f)) < 1
        rw [← hG', Polynomial.eval_map] at hlt
        have e := Polynomial.eval₂_at_apply (p := G') ((adjoinOverGround κ K).val : adjoinOverGround κ K →+* Ω) f
        exact (congrArg (normValuation Ω) e).symm.trans_lt hlt)
  exact ⟨fun l => W l, h1, (algebraicIndependentResidues_restrict_iff W).1 h2⟩

noncomputable def groundEquivMap (Q : K →ₐ[k] Ω) (h : ∀ c ∈ κ, c ∈ K) : κ ≃+* movedGround κ Q :=
  RingEquiv.ofBijective
    (((Q : K →+* Ω).comp (Subfield.inclusion (show κ ≤ K.toSubfield from h))).codRestrict (movedGround κ Q)
      fun c => ⟨⟨c, h c c.2⟩, c.2, rfl⟩)
    ⟨RingHom.injective _, by rintro ⟨_, c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩⟩

theorem groundEquivMap_apply (Q : K →ₐ[k] Ω) (h : ∀ c ∈ κ, c ∈ K) (c : κ) : (groundEquivMap Q h c : Ω) = Q ⟨c, h c c.2⟩ := rfl

omit [IsUltrametricDist Ω] in
theorem trdeg_add_trdeg (A B E : Type u) [Field A] [Field B] [Field E] [Algebra A B] [Algebra B E] [Algebra A E]
    [IsScalarTower A B E] : Algebra.trdeg A B + Algebra.trdeg B E = Algebra.trdeg A E := trdeg_add_eq A B

theorem trdeg_adjoinOverGround_movedGround (h : IsSmallFiniteTypeOverGround κ K) (Q : K →ₐ[k] Ω) :
    Algebra.trdeg (movedGround κ Q) (adjoinOverGround (movedGround κ Q) Q.fieldRange) = Algebra.trdeg κ (adjoinOverGround κ K) := by
  have hm := mem_adjoin_subfield_iff_mem (movedGround_subset_fieldRange (κ := κ) Q)
  let φ : adjoinOverGround κ K →+* adjoinOverGround (movedGround κ Q) Q.fieldRange :=
    ((Q : K →+* Ω).comp (Subfield.inclusion (show (adjoinOverGround κ K).toSubfield ≤ K.toSubfield from
      fun f hf => (mem_adjoinOverGround_iff h f).1 hf))).codRestrict _ fun f => (hm _).2 ⟨_, rfl⟩
  have hφ : Function.Bijective φ := ⟨φ.injective, fun y => by
    obtain ⟨x, hx⟩ := (hm _).1 y.2
    exact ⟨⟨x, (mem_adjoinOverGround_iff h _).2 x.2⟩, Subtype.ext hx⟩⟩
  letI : Algebra κ (movedGround κ Q) := (groundEquivMap Q h.mem_of_mem_ground).toRingHom.toAlgebra
  letI : Algebra κ (adjoinOverGround (movedGround κ Q) Q.fieldRange) := ((algebraMap (movedGround κ Q) _).comp (groundEquivMap Q h.mem_of_mem_ground).toRingHom).toAlgebra
  haveI : IsScalarTower κ (movedGround κ Q) (adjoinOverGround (movedGround κ Q) Q.fieldRange) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : adjoinOverGround κ K ≃ₐ[κ] adjoinOverGround (movedGround κ Q) Q.fieldRange :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective φ hφ) fun c => Subtype.ext rfl
  have h0 : Algebra.trdeg κ (movedGround κ Q) = 0 := by
    haveI : Algebra.IsAlgebraic κ (movedGround κ Q) := ⟨fun x => by
      obtain ⟨c, rfl⟩ := (groundEquivMap Q h.mem_of_mem_ground).surjective x; exact isAlgebraic_algebraMap c⟩
    exact trdeg_eq_zero
  have := trdeg_add_trdeg κ (movedGround κ Q) (adjoinOverGround (movedGround κ Q) Q.fieldRange)
  rw [h0, zero_add] at this
  rw [this, e.trdeg_eq]

theorem trdeg_adjoinOverGround_sup_transcendental (h : IsSmallFiniteTypeOverGround κ K) {t : Ω} (ht : Transcendental K t) :
    Algebra.trdeg κ (adjoinOverGround κ (K ⊔ k⟮t⟯ : IntermediateField k Ω)) = Algebra.trdeg κ (adjoinOverGround κ K) + 1 := by
  have hKm := mem_adjoinOverGround_iff h
  have e : adjoinOverGround κ (K ⊔ k⟮t⟯ : IntermediateField k Ω) = adjoinOverGround κ K ⊔ κ⟮t⟯ := by
    apply le_antisymm
    · refine adjoin_le_iff.2 fun x hx => ?_
      refine (Subfield.closure_le (t := (adjoinOverGround κ K ⊔ κ⟮t⟯).toSubfield)).2 ?_ (sup_adjoin_subset_closure K {t} x hx)
      rintro y (hy | rfl)
      · exact (le_sup_left : adjoinOverGround κ K ≤ _) ((hKm y).2 hy)
      · exact (le_sup_right : κ⟮y⟯ ≤ _) (mem_adjoin_simple_self κ y)
    · refine sup_le (adjoin.mono _ _ _ fun x hx => (le_sup_left : K ≤ _) hx) (adjoin_simple_le_iff.2 ?_)
      exact subset_adjoin _ _ ((le_sup_right : k⟮t⟯ ≤ K ⊔ k⟮t⟯) (mem_adjoin_simple_self k t))
  rw [e]
  refine trdeg_sup_adjoin_of_transcendental fun ⟨P, hP, h0⟩ => ht ?_
  let i : adjoinOverGround κ K →+* K := Subfield.inclusion (show (adjoinOverGround κ K).toSubfield ≤ K.toSubfield from fun f hf => (hKm f).1 hf)
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).2 hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0

end PushedPoint
end Desingularization.LogResolution.PushedBall
