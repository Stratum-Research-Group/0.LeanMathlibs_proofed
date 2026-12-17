import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ThickLocalUniformization.ThickComap
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusEvaluation
import Desingularization.LogResolution.ThickLocalUniformization.CompleteAlgClosedAmbient
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationClosure
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def topologicalClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  { carrier := closure (L : Set Ω)
    mul_mem' := fun ha hb => L.toSubfield.topologicalClosure.mul_mem ha hb
    one_mem' := L.toSubfield.topologicalClosure.one_mem
    add_mem' := fun ha hb => L.toSubfield.topologicalClosure.add_mem ha hb
    zero_mem' := L.toSubfield.topologicalClosure.zero_mem
    algebraMap_mem' := fun c => subset_closure (L.algebraMap_mem c)
    inv_mem' := fun _ hx => L.toSubfield.topologicalClosure.inv_mem hx }

theorem le_topologicalClosure (L : IntermediateField k Ω) : L ≤ topologicalClosure L := fun _ hx => subset_closure hx

theorem exists_derivation_topologicalClosure_extends [CompleteSpace Ω] (L : IntermediateField k Ω) (D : Derivation k L Ω) (M : ℝ≥0)
    (hD : ∀ f : L, ‖D f‖₊ ≤ M * ‖(f : Ω)‖₊) :
    ∃ D' : Derivation k (topologicalClosure L) Ω, (∀ (f : L) (g : topologicalClosure L), (g : Ω) = f → D' g = D f) ∧
      ∀ g : topologicalClosure L, ‖D' g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  set ι : L → topologicalClosure L := fun f => ⟨f, le_topologicalClosure L f.2⟩ with hι
  have hval : ∀ f : L, ((ι f : topologicalClosure L) : Ω) = f := fun _ => rfl
  have hui : IsUniformInducing ι := by
    refine IsUniformInducing.of_comp (g := ((↑) : topologicalClosure L → Ω)) ?_ uniformContinuous_subtype_val ?_
    · exact uniformContinuous_subtype_val.subtype_mk _
    · exact isUniformInducing_val (L : Set Ω)
  have hdr : DenseRange ι := by
    intro g
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h1 : ((↑) : topologicalClosure L → Ω) '' Set.range ι = (L : Set Ω) := by
      ext z; constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact f.2
      · intro hz; exact ⟨ι ⟨z, hz⟩, ⟨_, rfl⟩, rfl⟩
    show (g : Ω) ∈ closure _
    have hg := g.2
    change (g : Ω) ∈ closure (L : Set Ω) at hg
    convert hg using 2
  have hlip : ∀ a b : L, ‖D a - D b‖₊ ≤ M * ‖(a : Ω) - b‖₊ := by
    intro a b; rw [← map_sub]; exact hD (a - b)
  have huc : UniformContinuous fun f : L => D f := by
    refine (LipschitzWith.of_dist_le_mul (K := M) fun a b => ?_).uniformContinuous
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have := hlip a b
    exact_mod_cast this
  set E := (hui.isDenseInducing hdr).extend (fun f : L => D f) with hEdef
  have hEι : ∀ f, E (ι f) = D f := uniformly_extend_of_ind hui hdr huc
  have hEc : Continuous E := (uniformContinuous_uniformly_extend hui hdr huc).continuous
  have hcv : Continuous ((↑) : topologicalClosure L → Ω) := continuous_subtype_val
  have hadd : ∀ a b, E (a + b) = E a + E b := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b => E (a + b) = E a + E b)
      (isClosed_eq (hEc.comp continuous_add) ((hEc.comp continuous_fst).add (hEc.comp continuous_snd)))
      (fun f g => ?_) a b
    rw [show ι f + ι g = ι (f + g) from Subtype.ext rfl, hEι, hEι, hEι, map_add]
  have hmul : ∀ a b : topologicalClosure L, E (a * b) = (a : Ω) * E b + (b : Ω) * E a := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b : topologicalClosure L => E (a * b) = (a : Ω) * E b + (b : Ω) * E a)
      (isClosed_eq (hEc.comp continuous_mul) (((hcv.comp continuous_fst).mul (hEc.comp continuous_snd)).add
        ((hcv.comp continuous_snd).mul (hEc.comp continuous_fst)))) (fun f g => ?_) a b
    rw [show ι f * ι g = ι (f * g) from Subtype.ext rfl, hEι, hEι, hEι, D.leibniz, Algebra.smul_def,
      Algebra.smul_def]
    rfl
  have hk : ∀ c : k, E (algebraMap k (topologicalClosure L) c) = 0 := by
    intro c
    rw [show algebraMap k (topologicalClosure L) c = ι (algebraMap k L c) from Subtype.ext rfl, hEι, D.map_algebraMap]
  let lin : topologicalClosure L →ₗ[k] Ω :=
    { toFun := E
      map_add' := hadd
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, hmul, hk, mul_zero, add_zero, Algebra.smul_def]
        rfl }
  let D' : Derivation k (topologicalClosure L) Ω := Derivation.mk' lin fun a b => by
    show E (a * b) = a • E b + b • E a
    rw [hmul, Algebra.smul_def, Algebra.smul_def]
    rfl
  refine ⟨D', fun f g hg => ?_, fun g => ?_⟩
  · have : g = ι f := Subtype.ext hg
    rw [this]; exact hEι f
  · show ‖E g‖₊ ≤ M * ‖(g : Ω)‖₊
    refine DenseRange.induction_on hdr (p := fun a : topologicalClosure L => ‖E a‖₊ ≤ M * ‖(a : Ω)‖₊) g
      (isClosed_le (continuous_nnnorm.comp hEc) (continuous_const.mul (continuous_nnnorm.comp hcv))) ?_
    intro f
    rw [hEι]; exact hD f

noncomputable def derivationOverGround (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {L : IntermediateField k Ω} (d : Derivation ℤ L L) : Derivation k L Ω where
  toFun f := (d f : Ω)
  map_add' f g := by simp
  map_smul' c f := by
    haveI : CharP L p := (RingHom.charP_iff_charP L.val.toRingHom p).2 inferInstance
    have h1 : (algebraMap k L c) ^ p = algebraMap k L c :=
      Subtype.ext (by simpa using (Subfield.mem_bot_iff_pow_eq_self Ω p).1 (hk c))
    have h2 : d (algebraMap k L c) = 0 := by rw [← h1, d.leibniz_pow]; simp
    rw [Algebra.smul_def, d.leibniz, h2]; simp [Algebra.smul_def]
  map_one_eq_zero' := by simp
  leibniz' f g := by
    show ((d (f * g) : L) : Ω) = f • ((d g : L) : Ω) + g • ((d f : L) : Ω)
    rw [d.leibniz]; simp [Algebra.smul_def]

theorem isThick_fieldRange_of_dense [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {L : IntermediateField k Ω} {D : ℕ} (t : Fin D → L) (ht : IsPBasis p t) (hT : IsThick p (Desingularization.restrict (normValuation Ω) L)) (ϑ : L →ₐ[k] Ω)
    (h1 : ∀ f, ϑ f ∈ closure (L : Set Ω)) (h2 : ∀ f ∈ L, f ∈ closure (Set.range ϑ)) :
    IsThick p (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) := by
  classical
  haveI : CharP L p := (RingHom.charP_iff_charP L.val.toRingHom p).2 inferInstance
  haveI : CharP (topologicalClosure L) p := (RingHom.charP_iff_charP (topologicalClosure L).val.toRingHom p).2 inferInstance
  obtain ⟨d, C, hd, hC⟩ := existsBoundedDualDerivationsOfThick p L _ D t ht hT
  choose D' hD' hb using fun j => exists_derivation_topologicalClosure_extends L (derivationOverGround p hk (d j)) C fun f => hC j f
  let δ : Fin D → Ω → Ω := fun j x => if h : x ∈ topologicalClosure L then D' j ⟨x, h⟩ else 0
  have hδ : ∀ j (x : topologicalClosure L), δ j x = D' j x := fun j x => dif_pos x.2
  have key : IsThick p ((normValuation Ω).comap (ϑ : L →+* Ω)) := by
    refine thickComapOfBoundedDerivations p L Ω (normValuation Ω) D t ht ⊤ (fun f => ⟨f, trivial, 1, trivial, one_ne_zero, by simp⟩) (fun _ => trivial)
      (ϑ : L →+* Ω) (topologicalClosure L).toSubring (fun f _ => h1 f) δ C (fun j => ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩)
      (fun j x hx => ?_) fun hdet => ?_
    · rw [hδ j ⟨x, hx⟩, hδ j ⟨y, hy⟩, ← map_add]; exact hδ j (⟨x, hx⟩ + ⟨y, hy⟩)
    · rw [hδ j ⟨x, hx⟩, hδ j ⟨y, hy⟩]
      exact (hδ j (⟨x, hx⟩ * ⟨y, hy⟩)).trans ((D' j).leibniz _ _)
    · rw [hδ j ⟨x, hx⟩]; exact hb j ⟨x, hx⟩
    obtain ⟨l, hl0, hl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    let Δ : topologicalClosure L → Ω := fun g => ∑ j, l j * D' j g
    have hcont : Continuous Δ := continuous_finsetSum _ fun j _ => continuous_const.mul
      (AddMonoidHomClass.continuous_of_bound (D' j) C fun g => by exact_mod_cast hb j g)
    let Zs : Subring (topologicalClosure L) :=
      { carrier := {g | Δ g = 0}
        mul_mem' := fun {x y} hx hy => by
          have e : Δ (x * y) = (x : Ω) * Δ y + (y : Ω) * Δ x := by
            simp only [Δ, Derivation.leibniz, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by
              show l j * ((x : Ω) * D' j y + (y : Ω) * D' j x) = _
              ring
          show Δ (x * y) = 0
          rw [e, show Δ y = 0 from hy, show Δ x = 0 from hx]; simp
        one_mem' := by simp [Δ]
        add_mem' := fun {x y} hx hy => by
          show Δ (x + y) = 0
          have e : Δ (x + y) = Δ x + Δ y := by simp only [Δ, map_add, mul_add, Finset.sum_add_distrib]
          rw [e, show Δ y = 0 from hy, show Δ x = 0 from hx, add_zero]
        zero_mem' := by simp [Δ]
        neg_mem' := fun {x} hx => by
          show Δ (-x) = 0
          have e : Δ (-x) = -Δ x := by simp only [Δ, map_neg, mul_neg, Finset.sum_neg_distrib]
          rw [e, show Δ x = 0 from hx, neg_zero] }
    let θ : L →+* topologicalClosure L := (ϑ : L →+* Ω).codRestrict (topologicalClosure L).toSubring h1
    have hp : ∀ g : topologicalClosure L, g ^ p ∈ Zs := fun g => by
      show ∑ j, l j * D' j (g ^ p) = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, mul_zero]
    have hti : ∀ i, θ (t i) ∈ Zs := fun i => by
      have := congrFun hl i
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      show ∑ j, l j * D' j (θ (t i)) = 0
      rw [← this]; exact Finset.sum_congr rfl fun j _ => by rw [← hδ]; rfl
    have hall : ∀ f, θ f ∈ Zs := fun f => by
      obtain ⟨a, ha, -⟩ := ht f
      rw [ha, map_sum]
      refine sum_mem fun I _ => ?_
      rw [map_mul, map_pow, map_prod]
      exact mul_mem (prod_mem fun i _ => by rw [map_pow]; exact pow_mem (hti i) _) (hp _)
    apply hl0; funext i
    have hcl : (⟨t i, le_topologicalClosure L (t i).2⟩ : topologicalClosure L) ∈ closure (Set.range θ) := by
      rw [closure_subtype]
      have : Subtype.val '' Set.range θ = Set.range ϑ := by rw [← Set.range_comp]; rfl
      rw [this]; exact h2 _ (t i).2
    have h0 : Δ ⟨t i, le_topologicalClosure L (t i).2⟩ = 0 :=
      (isClosed_eq hcont continuous_const).closure_subset_iff.2 (by rintro _ ⟨f, rfl⟩; exact hall f) hcl
    simp only [Δ] at h0
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [hD' j (t i) _ rfl]; show l j * ((d j (t i) : L) : Ω) = 0; rw [hd, if_neg hj]; simp) (by simp),
      hD' i (t i) _ rfl] at h0
    have : (derivationOverGround p hk (d i) (t i)) = 1 := by show ((d i (t i) : L) : Ω) = 1; rw [hd, if_pos rfl]; simp
    rw [this, mul_one] at h0; exact h0
  exact ValuationTransport.isThick_map p (AlgEquiv.ofInjectiveField ϑ).toRingEquiv (fun _ => rfl) key

end Desingularization.LogResolution.PushedBall.DerivationClosure
