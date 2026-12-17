import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
open Desingularization.LogResolution.ValuationCenters Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
namespace CenterSubalgebra

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {κ : Subfield Ω} {B : Subalgebra k Ω}

def extendScalars (B : Subalgebra k Ω) (h : ∀ c ∈ κ, c ∈ B) : Subalgebra κ Ω :=
  { B.toSubring with algebraMap_mem' := fun c => h c c.2 }

theorem mem_extendScalars {h : ∀ c ∈ κ, c ∈ B} {f : Ω} : f ∈ extendScalars B h ↔ f ∈ B := Iff.rfl

def restrictScalars (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (A : Subalgebra κ Ω) : Subalgebra k Ω :=
  { A.toSubring with algebraMap_mem' := fun c => A.algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩ }

theorem mem_restrictScalars {hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)} {A : Subalgebra κ Ω} {f : Ω} :
    f ∈ restrictScalars hk A ↔ f ∈ A := Iff.rfl

theorem restrictScalars_adjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (S : Set Ω) :
    restrictScalars hk (Algebra.adjoin κ S) = Algebra.adjoin k ((κ : Set Ω) ∪ S) := by
  apply le_antisymm
  · have : Algebra.adjoin κ S ≤ extendScalars (Algebra.adjoin k ((κ : Set Ω) ∪ S)) fun c hc => Algebra.subset_adjoin (Or.inl hc) :=
      Algebra.adjoin_le fun z hz => Algebra.subset_adjoin (R := k) (Or.inr hz)
    exact fun f hf => this hf
  · refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · exact (Algebra.adjoin κ S).algebraMap_mem ⟨z, hz⟩
    · exact Algebra.subset_adjoin (R := κ) hz

theorem fg_extendScalars (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B) :
    (extendScalars B hB.ground_mem).FG := by
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin
  refine ⟨S, SetLike.ext fun f => ?_⟩
  rw [mem_extendScalars, ← mem_restrictScalars (hk := hk), restrictScalars_adjoin, ← hS]

theorem isUnit_iff_valuation_eq_one (hB : ∀ f ∈ B, w f ≤ 1) (f : centerSubalgebra w B) : IsUnit f ↔ w (f : Ω) = 1 := by
  constructor
  · intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have e : w (f : Ω) * w (u : Ω) = 1 := by rw [← map_mul, ← Subalgebra.coe_mul, hu']; simp
    refine le_antisymm (valuation_le_one_of_mem_centerSubalgebra hB _ f.2) ?_
    rw [← e]; exact mul_le_of_le_one_right' (valuation_le_one_of_mem_centerSubalgebra hB _ u.2)
  · intro h1
    have h0 : (f : Ω) ≠ 0 := fun h => by simp [h] at h1
    exact IsUnit.of_mul_eq_one ⟨_, inv_mem_centerSubalgebra f.2 h1⟩ (Subtype.ext (mul_inv_cancel₀ h0))

theorem mem_nonunits_iff_valuation_lt_one (hB : ∀ f ∈ B, w f ≤ 1) (f : centerSubalgebra w B) : f ∈ nonunits (centerSubalgebra w B) ↔ w (f : Ω) < 1 := by
  rw [mem_nonunits_iff, isUnit_iff_valuation_eq_one hB]
  exact ⟨fun h => lt_of_le_of_ne (valuation_le_one_of_mem_centerSubalgebra hB _ f.2) h, ne_of_lt⟩

theorem isLocalRing_centerSubalgebra (hB : ∀ f ∈ B, w f ≤ 1) : IsLocalRing (centerSubalgebra w B) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => (mem_nonunits_iff_valuation_lt_one hB _).2
    (lt_of_le_of_lt (w.map_add _ _) (max_lt ((mem_nonunits_iff_valuation_lt_one hB a).1 ha) ((mem_nonunits_iff_valuation_lt_one hB b).1 hb)))

section
variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem coe_sum_pMonomial_mul_pow {R : Subalgebra k Ω} {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (a : (ι → Fin (ringExpChar Ω)) → R) :
    ((∑ I, pMonomial (ringExpChar Ω) t I * a I ^ ringExpChar Ω : R) : Ω) =
      ∑ I, pMonomial (ringExpChar Ω) (fun i => (t i : Ω)) I * (a I : Ω) ^ ringExpChar Ω := by
  simp [pMonomial]

theorem charP_subalgebra (R : Subalgebra k Ω) : CharP R (ringExpChar Ω) :=
  R.val.toRingHom.charP Subtype.val_injective (ringExpChar Ω)

theorem isFrobeniusFinite_groundField (hB : IsAffineModel κ w K B) : IsFrobeniusFinite (ringExpChar Ω) κ := by
  obtain ⟨_, h⟩ := hB.1.2.1
  exact h

theorem isFrobeniusFinite_centerSubalgebra (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B)
    [CharP (centerSubalgebra w B) (ringExpChar Ω)] :
    IsFrobeniusFinite (ringExpChar Ω) (centerSubalgebra w B) := by
  classical
  obtain ⟨n, G, hG, hall⟩ := MonomialDenominators.exists_fin_hasPBasisComponentsIn_of_fg (p := ringExpChar Ω) (isFrobeniusFinite_groundField hB) (extendScalars B hB.ground_mem) (fg_extendScalars hk hB)
  have hsp : PSpansWithin (ringExpChar Ω) (MonomialDenominators.centerLocalization w (extendScalars B hB.ground_mem) : Set Ω) G :=
    CenterLocalizationPSpan.pSpansWithin_of_isRingOfFractionsIn ⟨MonomialDenominators.le_centerLocalization _, by
      rintro _ ⟨a, ha, b, hb, h1, rfl⟩
      have h0 : b ≠ 0 := fun h => by simp [h] at h1
      exact ⟨b, hb, h0, inv_mem_centerSubalgebra (B := B) (le_centerSubalgebra B hb) h1, by rwa [div_mul_cancel₀ _ h0]⟩⟩
      fun a ha => MonomialDenominators.hasPBasisComponentsIn_of_le (MonomialDenominators.le_centerLocalization _) (hall a ha)
  let G' : Fin n → centerSubalgebra w B := fun i => ⟨G i, le_centerSubalgebra B (hG i)⟩
  refine @Module.Finite.of_fg_top _ _ _ _ ((frobenius (centerSubalgebra w B) (ringExpChar Ω)).toAlgebra.toModule)
    ⟨Finset.univ.image (pMonomial (ringExpChar Ω) G'), ?_⟩
  letI : Module (centerSubalgebra w B) (centerSubalgebra w B) := (frobenius (centerSubalgebra w B) (ringExpChar Ω)).toAlgebra.toModule
  rw [eq_top_iff]
  rintro f -
  obtain ⟨a, ha, e⟩ := hsp f f.2
  have : f = ∑ I, (⟨a I, ha I⟩ : centerSubalgebra w B) ^ ringExpChar Ω * pMonomial (ringExpChar Ω) G' I := by
    apply Subtype.ext
    rw [e]
    simp [pMonomial, G', mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ (⟨a I, ha I⟩ : centerSubalgebra w B)
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ I))))

theorem mem_closure_pow_union_range_params (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B) {r c s : ℕ} {x : Fin r → Ω}
    {y : Fin c → Ω} {W : Fin s → Ω} (hx : ∀ i, x i ∈ centerSubalgebra w B ∧ w (x i) < 1) (hy : ∀ j, y j ∈ centerSubalgebra w B ∧ w (y j) < 1)
    (hW : ∀ l, W l ∈ centerSubalgebra w B) (hmax : ∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) (Sum.elim x y) f)
    (hpb : ∀ f ∈ centerSubalgebra w B, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ centerSubalgebra w B) ∧
      w (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ ringExpChar Ω) < 1) :
    ∀ f ∈ centerSubalgebra w B, f ∈ Subring.closure ({z | ∃ a ∈ centerSubalgebra w B, z = a ^ ringExpChar Ω} ∪
      Set.range (Sum.elim x (Sum.elim y W))) := by
  classical
  have := isLocalRing_centerSubalgebra hB.2.1
  have := charP_subalgebra (centerSubalgebra w B)
  have hm : ∀ f : centerSubalgebra w B, f ∈ IsLocalRing.maximalIdeal (centerSubalgebra w B) ↔ w (f : Ω) < 1 :=
    fun f => mem_nonunits_iff_valuation_lt_one hB.2.1 f
  let z : Fin r ⊕ Fin c → centerSubalgebra w B :=
    fun i => ⟨Sum.elim x y i, by rcases i with i | j; exacts [(hx i).1, (hy j).1]⟩
  let u : Fin (r + c) → centerSubalgebra w B := z ∘ finSumFinEquiv.symm
  let W' : Fin s → centerSubalgebra w B := fun l => ⟨W l, hW l⟩
  have hspan : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal (centerSubalgebra w B) := by
    rw [show Set.range u = Set.range z from finSumFinEquiv.symm.surjective.range_comp z]
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      refine (hm _).2 ?_
      rcases i with i | j; exacts [(hx i).2, (hy j).2]
    · intro f hf
      exact (memIdealSpan_iff_mem_span (fun i => (z i).2) f).1 (hmax f f.2 ((hm f).1 hf))
  have hRS : ResiduePIndependence.IsResiduePSpanning (ringExpChar Ω) W' := fun f => by
    obtain ⟨g, hg, e⟩ := hpb f f.2
    refine ⟨fun I => ⟨g I, hg I⟩, (hm _).2 ?_⟩
    rw [Subalgebra.coe_sub, coe_sum_pMonomial_mul_pow]; exact e
  have hsp := ResiduePIndependence.exists_eq_sum_pMonomial_of_sub_mem_span_pow (isFrobeniusFinite_centerSubalgebra hk hB) (Sum.elim u W') u (fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩)
    (ResiduePIndependence.exists_sub_sum_pMonomial_sum_elim_mem_span_pow (r + c) _ u hspan W' hRS)
  intro f hf
  obtain ⟨a, ha⟩ := hsp ⟨f, hf⟩
  have e := congrArg Subtype.val ha
  rw [coe_sum_pMonomial_mul_pow] at e
  change f = _ at e
  rw [e]
  refine Subring.sum_mem _ fun I _ => Subring.mul_mem _ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
    (Subring.subset_closure (Or.inl ⟨a I, (a I).2, rfl⟩))
  refine Subring.subset_closure (Or.inr ?_)
  rcases i with i | l
  · show ∃ j, _ = ((z (finSumFinEquiv.symm i) : centerSubalgebra w B) : Ω)
    rcases finSumFinEquiv.symm i with i | j
    exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr (Sum.inl j), rfl⟩]
  · exact ⟨Sum.inr (Sum.inr l), rfl⟩

theorem existsUnique_sum_pMonomial_of_closure {R : Subalgebra k Ω} (hRK : ∀ f ∈ R, f ∈ K) (hfr : ∀ f ∈ K, ∃ g ∈ R, ∃ h ∈ R, f = g / h)
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → Ω} (ht : ∀ i, t i ∈ R)
    (hsp : ∀ f ∈ R, f ∈ Subring.closure ({z | ∃ a ∈ R, z = a ^ ringExpChar Ω} ∪ Set.range t))
    (hD : HasPDegree K (Fintype.card ι)) :
    ∀ f ∈ K, ∃! a : (ι → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ K) ∧
      f = ∑ I, (∏ j, t j ^ (I j : ℕ)) * a I ^ ringExpChar Ω := by
  have : CharP K (ringExpChar Ω) := (RingHom.charP_iff_charP K.val.toRingHom (ringExpChar Ω)).2 inferInstance
  let t' : ι → K := fun i => ⟨t i, hRK _ (ht i)⟩
  let T : Subring K := Subring.closure ({x | ∃ a : K, x = a ^ ringExpChar Ω} ∪ Set.range t')
  have hT : ∀ f (hf : f ∈ R), (⟨f, hRK f hf⟩ : K) ∈ T := by
    intro f hf
    have : Subring.closure ({z | ∃ a ∈ R, z = a ^ ringExpChar Ω} ∪ Set.range t) ≤ T.map K.val.toRingHom := by
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, Subring.subset_closure (Or.inl ⟨⟨a, hRK a ha⟩, rfl⟩), rfl⟩
      · exact ⟨_, Subring.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩
    obtain ⟨g, hg, e⟩ := this (hsp f hf)
    rwa [show (⟨f, hRK f hf⟩ : K) = g from Subtype.ext e.symm]
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) t' := by
    refine Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubfield.isPBasis_of_forall_mem_closure (ringExpChar Ω) t' _ rfl hD fun f => ?_
    obtain ⟨g, hg, h, hh, e⟩ := hfr f f.2
    by_cases h0 : h = 0
    · rw [show f = 0 from Subtype.ext (by simp [e, h0])]; exact T.zero_mem
    have h1 : f = (⟨g * h ^ (ringExpChar Ω - 1), hRK _ (R.mul_mem hg (R.pow_mem hh _))⟩ : K) *
        (⟨h, hRK h hh⟩ : K)⁻¹ ^ ringExpChar Ω := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, IntermediateField.coe_inv]
      rw [e]
      conv_rhs => rw [← Nat.sub_add_cancel hq.out.one_lt.le, pow_succ, Nat.add_sub_cancel, inv_pow]
      field_simp
    rw [h1]
    exact T.mul_mem (hT _ (R.mul_mem hg (R.pow_mem hh _))) (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
  intro f hf
  obtain ⟨a, ha, hu⟩ := hpb ⟨f, hf⟩
  refine ⟨fun I => a I, ⟨fun I => (a I).2, ?_⟩, fun b hb => ?_⟩
  · have := congrArg Subtype.val ha
    simpa [t'] using this
  · have := hu (fun I => ⟨b I, hb.1 I⟩) (Subtype.ext (by simpa [t'] using hb.2))
    funext I; rw [← this]

end
end CenterSubalgebra
end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
