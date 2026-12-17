import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
namespace FrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {κ : Subfield Ω} {B : Subalgebra k Ω}

theorem valuation_algebraMap_eq_one_of_ne_zero (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] :
    ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := by
  intro c hc
  have h1 : (algebraMap k Ω c) ^ p = algebraMap k Ω c :=
    (Subfield.mem_bot_iff_pow_eq_self Ω p).1 (hk c)
  have h0 : w (algebraMap k Ω c) ≠ 0 := by simpa using hc
  have h2 : w (algebraMap k Ω c) ^ (p - 1) = 1 := by
    have := congrArg w h1
    rw [map_pow, ← Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, pow_succ] at this
    exact mul_right_cancel₀ h0 (this.trans (one_mul _).symm)
  exact (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).1 h2

def toGroundSubalgebra (B : Subalgebra k Ω) (h : ∀ c ∈ κ, c ∈ B) : Subalgebra κ Ω :=
  { B.toSubring with algebraMap_mem' := fun c => h c c.2 }

theorem mem_toGroundSubalgebra {h : ∀ c ∈ κ, c ∈ B} {f : Ω} : f ∈ toGroundSubalgebra B h ↔ f ∈ B := Iff.rfl

def ofGroundSubalgebra (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (A : Subalgebra κ Ω) : Subalgebra k Ω :=
  { A.toSubring with algebraMap_mem' := fun c => A.algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩ }

theorem mem_ofGroundSubalgebra {hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)} {A : Subalgebra κ Ω} {f : Ω} :
    f ∈ ofGroundSubalgebra hk A ↔ f ∈ A := Iff.rfl

theorem ofGroundSubalgebra_adjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (S : Set Ω) :
    ofGroundSubalgebra hk (Algebra.adjoin κ S) = Algebra.adjoin k ((κ : Set Ω) ∪ S) := by
  apply le_antisymm
  · have : Algebra.adjoin κ S ≤
        toGroundSubalgebra (Algebra.adjoin k ((κ : Set Ω) ∪ S)) fun c hc => Algebra.subset_adjoin (Or.inl hc) :=
      Algebra.adjoin_le fun z hz => Algebra.subset_adjoin (R := k) (Or.inr hz)
    exact fun f hf => this hf
  · refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · exact (Algebra.adjoin κ S).algebraMap_mem ⟨z, hz⟩
    · exact Algebra.subset_adjoin (R := κ) hz

theorem toGroundSubalgebra_fg (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B) :
    (toGroundSubalgebra B hB.ground_subset).FG := by
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin_union
  refine ⟨S, SetLike.ext fun f => ?_⟩
  rw [mem_toGroundSubalgebra, ← mem_ofGroundSubalgebra (hk := hk), ofGroundSubalgebra_adjoin, ← hS]

theorem isUnit_centerSubalgebra_iff (hB : ∀ f ∈ B, w f ≤ 1) (f : centerSubalgebra w B) : IsUnit f ↔ w (f : Ω) = 1 := by
  constructor
  · intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have e : w (f : Ω) * w (u : Ω) = 1 := by rw [← map_mul, ← Subalgebra.coe_mul, hu']; simp
    refine le_antisymm (centerSubalgebra_le_one hB _ f.2) ?_
    rw [← e]; exact mul_le_of_le_one_right' (centerSubalgebra_le_one hB _ u.2)
  · intro h1
    have h0 : (f : Ω) ≠ 0 := fun h => by simp [h] at h1
    exact IsUnit.of_mul_eq_one ⟨_, inv_mem_centerSubalgebra f.2 h1⟩ (Subtype.ext (mul_inv_cancel₀ h0))

theorem mem_nonunits_centerSubalgebra_iff (hB : ∀ f ∈ B, w f ≤ 1) (f : centerSubalgebra w B) :
    f ∈ nonunits (centerSubalgebra w B) ↔ w (f : Ω) < 1 := by
  rw [mem_nonunits_iff, isUnit_centerSubalgebra_iff hB]
  exact ⟨fun h => lt_of_le_of_ne (centerSubalgebra_le_one hB _ f.2) h, ne_of_lt⟩

theorem isLocalRing_centerSubalgebra (hB : ∀ f ∈ B, w f ≤ 1) : IsLocalRing (centerSubalgebra w B) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => (mem_nonunits_centerSubalgebra_iff hB _).2
    (lt_of_le_of_lt (w.map_add _ _) (max_lt ((mem_nonunits_centerSubalgebra_iff hB a).1 ha) ((mem_nonunits_centerSubalgebra_iff hB b).1 hb)))

theorem isNoetherianRing_centerSubalgebra (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B) :
    IsNoetherianRing (centerSubalgebra w B) :=
  MonomialDenominators.isNoetherianRing_centerLocalization (v := w) (toGroundSubalgebra B hB.ground_subset) (toGroundSubalgebra_fg hk hB)

section
variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem coe_sum_pMonomial_mul_pow {R : Subalgebra k Ω} {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (a : (ι → Fin (ringExpChar Ω)) → R) :
    ((∑ I, pMonomial (ringExpChar Ω) t I * a I ^ ringExpChar Ω : R) : Ω) =
      ∑ I, pMonomial (ringExpChar Ω) (fun i => (t i : Ω)) I * (a I : Ω) ^ ringExpChar Ω := by
  simp [pMonomial]

theorem charP_subalgebra (R : Subalgebra k Ω) : CharP R (ringExpChar Ω) :=
  R.val.toRingHom.charP Subtype.val_injective (ringExpChar Ω)

theorem isFrobeniusFinite_groundField_of_isAffineModel (hB : IsAffineModel κ w K B) : IsFrobeniusFinite (ringExpChar Ω) κ := by
  obtain ⟨_, h⟩ := hB.1.2.1
  exact h

theorem isFrobeniusFinite_centerSubalgebra_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B)
    [CharP (centerSubalgebra w B) (ringExpChar Ω)] :
    IsFrobeniusFinite (ringExpChar Ω) (centerSubalgebra w B) := by
  classical
  obtain ⟨n, G, hG, hall⟩ :=
    MonomialDenominators.exists_fin_hasPBasisComponentsIn_of_fg (p := ringExpChar Ω) (isFrobeniusFinite_groundField_of_isAffineModel hB) (toGroundSubalgebra B hB.ground_subset) (toGroundSubalgebra_fg hk hB)
  have hsp : PSpansWithin (ringExpChar Ω) (MonomialDenominators.centerLocalization w (toGroundSubalgebra B hB.ground_subset) : Set Ω) G :=
    CenterLocalizationPSpan.pSpansWithin_of_isRingOfFractionsIn ⟨MonomialDenominators.le_centerLocalization _, by
      rintro _ ⟨a, ha, b, hb, h1, rfl⟩
      have h0 : b ≠ 0 := fun h => by simp [h] at h1
      exact ⟨b, hb, h0, inv_mem_centerSubalgebra (B := B) (le_centerSubalgebra B hb) h1, by rwa [div_mul_cancel₀ _ h0]⟩⟩
      fun a ha => MonomialDenominators.hasPBasisComponentsIn_of_le (MonomialDenominators.le_centerLocalization _) (hall a ha)
  let G' : Fin n → centerSubalgebra w B := fun i => ⟨G i, le_centerSubalgebra B (hG i)⟩
  refine @Module.Finite.of_fg_top _ _ _ _
    ((frobenius (centerSubalgebra w B) (ringExpChar Ω)).toAlgebra.toModule)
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

theorem mem_closure_pow_union_range_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B) {r c s : ℕ}
    {x : Fin r → Ω} {y : Fin c → Ω} {W : Fin s → Ω} (hx : ∀ i, x i ∈ centerSubalgebra w B ∧ w (x i) < 1)
    (hy : ∀ j, y j ∈ centerSubalgebra w B ∧ w (y j) < 1) (hW : ∀ l, W l ∈ centerSubalgebra w B)
    (hmax : ∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) (Sum.elim x y) f)
    (hpb : ∀ f ∈ centerSubalgebra w B, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ centerSubalgebra w B) ∧
      w (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ ringExpChar Ω) < 1) :
    ∀ f ∈ centerSubalgebra w B, f ∈ Subring.closure ({z | ∃ a ∈ centerSubalgebra w B, z = a ^ ringExpChar Ω} ∪
      Set.range (Sum.elim x (Sum.elim y W))) := by
  classical
  have := isLocalRing_centerSubalgebra hB.2.1
  have := charP_subalgebra (centerSubalgebra w B)
  have hm : ∀ f : centerSubalgebra w B, f ∈ IsLocalRing.maximalIdeal (centerSubalgebra w B) ↔ w (f : Ω) < 1 :=
    fun f => mem_nonunits_centerSubalgebra_iff hB.2.1 f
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
  have hsp := ResiduePIndependence.exists_eq_sum_pMonomial_of_sub_mem_span_pow (isFrobeniusFinite_centerSubalgebra_of_isAffineModel hk hB) (Sum.elim u W') u (fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩)
    (ResiduePIndependence.exists_sub_sum_pMonomial_sum_elim_mem_span_pow (r + c) _ u hspan W' hRS)
  intro f hf
  obtain ⟨a, ha⟩ := hsp ⟨f, hf⟩
  have e := congrArg Subtype.val ha
  rw [coe_sum_pMonomial_mul_pow] at e
  change f = _ at e
  rw [e]
  refine Subring.sum_mem _ fun I _ =>
    Subring.mul_mem _ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
      (Subring.subset_closure (Or.inl ⟨a I, (a I).2, rfl⟩))
  refine Subring.subset_closure (Or.inr ?_)
  rcases i with i | l
  · show ∃ j, _ = ((z (finSumFinEquiv.symm i) : centerSubalgebra w B) : Ω)
    rcases finSumFinEquiv.symm i with i | j
    exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr (Sum.inl j), rfl⟩]
  · exact ⟨Sum.inr (Sum.inr l), rfl⟩

theorem existsUnique_pMonomial_sum_of_mem_closure {R : Subalgebra k Ω} (hRK : ∀ f ∈ R, f ∈ K) (hfr : ∀ f ∈ K, ∃ g ∈ R, ∃ h ∈ R, f = g / h)
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → Ω} (ht : ∀ i, t i ∈ R)
    (hsp : ∀ f ∈ R, f ∈ Subring.closure ({z | ∃ a ∈ R, z = a ^ ringExpChar Ω} ∪ Set.range t))
    (hD : HasPDegree K (Fintype.card ι)) :
    ∀ f ∈ K, ∃! a : (ι → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ K) ∧
      f = ∑ I, (∏ j, t j ^ (I j : ℕ)) * a I ^ ringExpChar Ω := by
  have : CharP K (ringExpChar Ω) :=
    (RingHom.charP_iff_charP K.val.toRingHom (ringExpChar Ω)).2 inferInstance
  let t' : ι → K := fun i => ⟨t i, hRK _ (ht i)⟩
  let T : Subring K := Subring.closure ({x | ∃ a : K, x = a ^ ringExpChar Ω} ∪ Set.range t')
  have hT : ∀ f (hf : f ∈ R), (⟨f, hRK f hf⟩ : K) ∈ T := by
    intro f hf
    have : Subring.closure ({z | ∃ a ∈ R, z = a ^ ringExpChar Ω} ∪ Set.range t) ≤
        T.map K.val.toRingHom := by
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

theorem exists_valuationChart_centerSubalgebra_eq (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsAffineModel κ w K B) {r c s : ℕ}
    {x : Fin r → Ω} {y : Fin c → Ω} {W : Fin s → Ω} (hx : ∀ i, x i ∈ centerSubalgebra w B ∧ w (x i) < 1)
    (hy : ∀ j, y j ∈ centerSubalgebra w B ∧ w (y j) < 1) (hW : ∀ l, W l ∈ centerSubalgebra w B)
    (hmax : ∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) (Sum.elim x y) f)
    (hvi : Desingularization.MultiplicativelyIndependentValues w x) (hr : r = Desingularization.rationalRank (Desingularization.restrict w K))
    (hpb : ∀ f ∈ centerSubalgebra w B, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ centerSubalgebra w B) ∧
      w (f - ∑ I, pMonomial (ringExpChar Ω) W I * g I ^ ringExpChar Ω) < 1)
    (hpi : ∀ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ centerSubalgebra w B) →
      w (∑ I, pMonomial (ringExpChar Ω) W I * g I ^ ringExpChar Ω) < 1 → ∀ I, w (g I) < 1)
    (hint : ResidueIntegral w K (centerSubalgebra w B)) (hD : HasPDegree K (r + c + s)) :
    ∃ C : ValuationChart w K, C.R = centerSubalgebra w B ∧ C.HasParams x y ∧ C.HasResidueCoords W := by
  refine ⟨ValuationChart.mk r c s x y W (centerSubalgebra w B) ⟨κ, B, hB, rfl⟩ hx hy hW
    (fun f hf h1 => memIdealSpan_sum_elim.1 (hmax f hf h1)) hvi hr hpb hpi hint ?_, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨rfl, fun _ => rfl⟩⟩
  refine existsUnique_pMonomial_sum_of_mem_closure (fun f hf => centerSubalgebra_le_toSubalgebra hB.le_toSubalgebra hf) (fun f hf => ?_) ?_
    (mem_closure_pow_union_range_of_isAffineModel hk hB hx hy hW hmax hpb) (by simpa [add_assoc] using hD)
  · obtain ⟨g, hg, h, hh, e⟩ := (hB.2.2 f).1 hf
    exact ⟨g, le_centerSubalgebra B hg, h, le_centerSubalgebra B hh, e⟩
  · rintro (i | j | l); exacts [(hx i).1, (hy j).1, hW l]

end
end FrobeniusFiniteness
end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
