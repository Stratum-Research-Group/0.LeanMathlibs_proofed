import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Algebra.KurschakStatement

open scoped Topology
open Polynomial UniformSpace
universe u

namespace Foliation.Curves.Local.Derivations
open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem relAlgClosure_blockTower_field {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω) :
    ∀ j, relAlgClosure (T.stageField F j) = T.stageField F j
  | 0 => relAlgClosure_relAlgClosure _
  | j + 1 => by
    by_cases h : j < T.numBlocks
    · rw [T.L_succ_of_lt F h]; exact relAlgClosure_relAlgClosure _
    · rw [T.L_succ_of_not_lt F h]; exact relAlgClosure_blockTower_field F T j

theorem mem_closure_of_breadth_eq_top (L : IntermediateField k Ω) {z : Ω} (h : breadth L z = ⊤) :
    z ∈ closure (L : Set Ω) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, hlt⟩ := (le_br_iff' L z ⊤).1 (h ▸ le_rfl) ((-Real.log ε : ℝ) : EReal)
    (EReal.coe_lt_top _)
  refine ⟨a, ha, ?_⟩
  rw [coe_lt_nu_iff', neg_neg, Real.exp_log hε] at hlt
  rw [dist_eq_norm]; exact hlt

theorem breadth_eq_top_of_mem_closure (L : IntermediateField k Ω) {z : Ω} (h : z ∈ closure (L : Set Ω)) :
    breadth L z = ⊤ := by
  refine top_le_iff.1 ((le_br_iff' L z ⊤).2 fun c hc => ?_)
  induction c using EReal.rec with
  | bot => exact ⟨0, L.zero_mem, by rw [sub_zero]; exact bot_lt_iff_ne_bot.2 (nu_ne_bot' z)⟩
  | coe c =>
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 h (Real.exp (-c)) (Real.exp_pos _)
    exact ⟨b, hb, (coe_lt_nu_iff' _ _).2 (by rwa [dist_eq_norm] at hd)⟩
  | top => exact absurd hc (lt_irrefl _)

theorem mem_of_isAlgebraic_of_isAlgClosed (E : IntermediateField k Ω) [IsAlgClosed E] {x : Ω}
    (hx : IsAlgebraic E x) : x ∈ E := by
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hx.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one E x hdeg
  rw [← hy]; exact y.2

theorem dense_of_relAlgClosure_eq_of_subset_closure [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hK5 : Algebra.KurschakCompletionAlgClosed.{u}) (L : IntermediateField k Ω) (hLalg : relAlgClosure L = L)
    (hnt : ∃ a ∈ L, a ≠ 0 ∧ ‖a‖ ≠ 1) (E0 : IntermediateField k Ω)
    (hE0 : (E0 : Set Ω) ⊆ closure (L : Set Ω)) (hdense : Dense (relAlgClosure E0 : Set Ω)) :
    Dense (L : Set Ω) := by
  obtain ⟨a, haL, ha0, ha1⟩ := hnt
  have hnt' : ∃ x : L, 1 < ‖x‖ := by
    have hn : ‖(⟨a, haL⟩ : L)‖ = ‖a‖ := rfl
    rcases lt_or_gt_of_ne ha1 with h | h
    · refine ⟨(⟨a, haL⟩ : L)⁻¹, ?_⟩
      rw [norm_inv, hn]
      exact (one_lt_inv₀ (norm_pos_iff.mpr ha0)).mpr h
    · exact ⟨⟨a, haL⟩, by rw [hn]; exact h⟩
  letI : NontriviallyNormedField L := { toNormedField := inferInstance, non_trivial := hnt' }
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  haveI : IsAlgClosed L := IsAlgClosed.of_exists_root L fun p hm hirr => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map (algebraMap L Ω))
      (by rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne')
    have hxL : x ∈ L := by
      rw [← hLalg, mem_relAlgClosure_iff]
      exact ⟨p, hm, by rw [← eval_map]; exact hx⟩
    refine ⟨⟨x, hxL⟩, ?_⟩
    have h2 : algebraMap L Ω (p.eval ⟨x, hxL⟩) = 0 := by
      rw [← eval₂_at_apply, ← eval_map]; exact hx
    exact (algebraMap L Ω).injective (h2.trans (_root_.map_zero _).symm)
  have hC : IsAlgClosed (Completion L) := (hK5 L).1
  let ι : L →+* Ω := algebraMap L Ω
  have hιc : Continuous ι := continuous_subtype_val
  let f := Completion.extensionHom ι hιc
  have hf_coe : ∀ a : L, f a = a := fun a => Completion.extensionHom_coe ι hιc a
  have hfc : Continuous f := Completion.continuous_extension
  have hfn : ∀ y, ‖f y‖ = ‖y‖ := fun y =>
    Completion.denseRange_coe.induction_on y (isClosed_eq (continuous_norm.comp hfc) continuous_norm)
      (fun a => by
        show ‖f a‖ = ‖(a : Completion L)‖
        rw [hf_coe, Completion.norm_coe]; rfl)
  have hclosed : IsClosed (Set.range f) :=
    ((AddMonoidHomClass.isometry_of_norm f hfn).isUniformInducing.isComplete_range).isClosed
  have hLr : (L : Set Ω) ⊆ Set.range f := fun x hx => ⟨((⟨x, hx⟩ : L) : Completion L), hf_coe _⟩
  have hcl : closure (L : Set Ω) ⊆ Set.range f := hclosed.closure_subset_iff.2 hLr
  have hrc : Set.range f ⊆ closure (L : Set Ω) := by
    rintro _ ⟨y, rfl⟩
    exact Completion.denseRange_coe.induction_on y (isClosed_closure.preimage hfc)
      (fun a => by
        show f a ∈ closure (L : Set Ω)
        rw [hf_coe]; exact subset_closure a.2)
  let Ek : IntermediateField k Ω :=
    { f.fieldRange with algebraMap_mem' := fun c => hLr (L.algebraMap_mem c) }
  have hmemE : ∀ x, x ∈ Ek ↔ x ∈ Set.range f := fun x => RingHom.mem_fieldRange
  let g : Completion L →+* Ek := f.codRestrict Ek (fun y => (hmemE _).2 ⟨y, rfl⟩)
  have hgb : Function.Bijective g :=
    ⟨g.injective, fun x => by
      obtain ⟨y, hy⟩ := (hmemE x).1 x.2
      exact ⟨y, Subtype.ext hy⟩⟩
  haveI : IsAlgClosed Ek := IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective g hgb)
  have hE0E : E0 ≤ Ek := fun x hx => (hmemE x).2 (hcl (hE0 hx))
  have hsub : (relAlgClosure E0 : Set Ω) ⊆ closure (L : Set Ω) := by
    intro x hx
    rw [SetLike.mem_coe, mem_relAlgClosure_iff] at hx
    have hxE : x ∈ Ek := mem_of_isAlgebraic_of_isAlgClosed Ek (isIntegral_of_intermediateField_le hE0E hx).isAlgebraic
    exact hrc ((hmemE x).1 hxE)
  exact dense_closure.1 (hdense.mono hsub)

theorem dense_field_of_isMaximalThick {K : IntermediateField k Ω} {F : MonomialFrame K} (h : IsStandardFramedSetup K F)
    (hK5 : Algebra.KurschakCompletionAlgClosed.{u}) {T : BlockTower Ω} (hT : T.IsMaximalThick F) :
    Dense ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω) := by
  obtain ⟨⟨hc0, hU, hS⟩, -⟩ := h
  haveI := hc0; haveI := hU; haveI := hS.completeSpace; haveI := hS.isAlgClosed
  have hKcl : (K : Set Ω) ⊆ closure (T.stageField F T.numBlocks : Set Ω) := fun z hz =>
    mem_closure_of_breadth_eq_top _ (hT.2.2 z hz)
  obtain ⟨a, haK, ha0, ha1⟩ := hS.exists_norm_ne_one
  obtain ⟨b, hbL, hd⟩ := Metric.mem_closure_iff.1 (hKcl haK) ‖a‖ (norm_pos_iff.2 ha0)
  rw [dist_eq_norm] at hd
  have hb : ‖b‖ = ‖a‖ := by
    have e : b = a + -(a - b) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hd.ne'),
      norm_neg, max_eq_left hd.le]
  have hb0 : b ≠ 0 := fun h0 => ha0 (norm_eq_zero.1 (by rw [← hb, h0, norm_zero]))
  exact dense_of_relAlgClosure_eq_of_subset_closure hK5 _ (relAlgClosure_blockTower_field F T _) ⟨b, hbL, hb0, by rw [hb]; exact ha1⟩ K hKcl
    hS.dense_relAlgClosure

end Foliation.Curves.Local.Derivations
