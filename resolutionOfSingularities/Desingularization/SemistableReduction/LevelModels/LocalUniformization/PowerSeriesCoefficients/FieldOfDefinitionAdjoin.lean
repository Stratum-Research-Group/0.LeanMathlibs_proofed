import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K]

namespace LinearRelationMap
open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LinearIndepFieldOfDefinition

theorem sum_map_smul_eq_zero_of_sum_smul_eq_zero {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) {ι : Type} [Fintype ι] (y : ι → K) (d : ι → k)
    (hy : ∀ i, y i ∈ K₀) (hs : ∑ i, d i • y i = 0) (π : k →+ k)
    (hπ : ∀ e a : k, algebraMap k K e ∈ K₀ → π (e * a) = e * π a) : ∑ i, π (d i) • y i = 0 := by
  classical
  let E : Subfield k := K₀.comap (algebraMap k K)
  let V := Submodule.span E (Set.range d)
  have : FiniteDimensional E V := FiniteDimensional.span_of_finite E (Set.finite_range d)
  let bs := Module.finBasis E V
  have hmem : ∀ i, d i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  let lam : ι → Fin (Module.finrank E V) → E := fun i t => bs.repr ⟨d i, hmem i⟩ t
  have hrep : ∀ i, d i = ∑ t, (lam i t : k) * (bs t : k) := by
    intro i
    calc d i = ((⟨d i, hmem i⟩ : V) : k) := rfl
      _ = _ := (congrArg Subtype.val (bs.sum_repr ⟨d i, hmem i⟩)).symm
      _ = _ := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rfl
  have hLIE : LinearIndepOverFieldOfDefinition K₀ (Finset.univ : Finset (Fin (Module.finrank E V))) (fun t => (bs t : k)) := by
    intro g hg hsum t _
    have hli := Fintype.linearIndependent_iff.mp bs.linearIndependent
      (fun t => (⟨g t, Subfield.mem_comap.mpr (hg t (Finset.mem_univ _))⟩ : E))
      (by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hsum
        rfl) t
    simpa using congrArg Subtype.val hli
  have key : ∑ t, (bs t : k) • (∑ i, (lam i t : k) • y i) = 0 := by
    rw [← hs]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hrep i, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [mul_comm]
  have hz : ∀ t, ∑ i, (lam i t : k) • y i = 0 := fun t =>
    eq_zero_of_sum_smul_eq_zero h _ Finset.univ rfl (fun t => (bs t : k)) hLIE (fun t => ∑ i, (lam i t : k) • y i)
      (fun t _ => K₀.sum_mem fun i _ => by
        rw [Algebra.smul_def]
        exact K₀.mul_mem (Subfield.mem_comap.mp (lam i t).2) (hy i)) key t (Finset.mem_univ _)
  have hπd : ∀ i, π (d i) = ∑ t, (lam i t : k) * π (bs t : k) := by
    intro i
    conv_lhs => rw [hrep i]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => hπ _ _ (Subfield.mem_comap.mp (lam i t).2)
  calc ∑ i, π (d i) • y i = ∑ t, π (bs t : k) • ∑ i, (lam i t : k) • y i := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hπd i, Finset.sum_smul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_comm]
    _ = 0 := by simp only [hz, smul_zero, Finset.sum_const_zero]

end LinearRelationMap
open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LinearRelationMap

theorem isFieldOfDefinition_adjoin_constant {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) (c : k) :
    IsFieldOfDefinition vk (Subfield.closure ((K₀ : Set K) ∪ {algebraMap k K c})) := by
  classical
  let K₂ : Subfield K := Subfield.closure ((K₀ : Set K) ∪ {algebraMap k K c})
  have h0 : ∀ f ∈ K₀, f ∈ K₂ := fun f hf => Subfield.subset_closure (Or.inl hf)
  have hγ : algebraMap k K c ∈ K₂ := Subfield.subset_closure (Or.inr rfl)
  show IsFieldOfDefinition vk K₂
  refine ⟨?fg, ?gen, ?ld⟩
  case fg =>
    obtain ⟨S, hS⟩ := h.fg
    refine ⟨insert (algebraMap k K c) S, le_antisymm ?_ ?_⟩
    · rw [Subfield.closure_le]
      rintro x (hx | hx)
      · have hle : K₀ ≤ Subfield.closure (algebraMap k K '' (DiscretelyValuedBaseSubfield.E₀ vk : Set k) ∪
            ((insert (algebraMap k K c) S : Finset K) : Set K)) := by
          rw [hS]
          refine Subfield.closure_mono ?_
          rintro z (hz | hz)
          · exact Or.inl hz
          · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hz)))
        exact hle hx
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
    · rw [Subfield.closure_le]
      rintro x (⟨e, he, rfl⟩ | hx)
      · apply h0; rw [hS]; exact Subfield.subset_closure (Or.inl ⟨e, he, rfl⟩)
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
        · exact hγ
        · apply h0; rw [hS]; exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr hx'))
  case gen =>
    rw [eq_top_iff, ← h.gen, Subfield.closure_le]
    rintro x (hx | hx)
    · exact Subfield.subset_closure (Or.inl (h0 x hx))
    · exact Subfield.subset_closure (Or.inr hx)
  case ld =>
    intro n x cc hx hc hs
    let ev : Polynomial K₀ →+* K := Polynomial.eval₂RingHom K₀.subtype (algebraMap k K c)
    have hC : ∀ y ∈ K₂, ∃ P D : Polynomial K₀, ev D ≠ 0 ∧ y * ev D = ev P := by
      intro y hy
      induction hy using Subfield.closure_induction with
      | mem y hy =>
        rcases hy with hf | hy
        · refine ⟨Polynomial.C ⟨y, hf⟩, 1, by simp, ?_⟩
          rw [map_one, mul_one]
          exact (Polynomial.eval₂_C K₀.subtype (algebraMap k K c) (a := ⟨y, hf⟩)).symm
        · rw [Set.mem_singleton_iff] at hy
          refine ⟨Polynomial.X, 1, by simp, ?_⟩
          rw [map_one, mul_one, hy]
          exact (Polynomial.eval₂_X K₀.subtype (algebraMap k K c)).symm
      | one => exact ⟨1, 1, by simp, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨P, D, hD, hP⟩ := hy
        obtain ⟨Q, F, hF, hQ'⟩ := hz
        exact ⟨P * F + Q * D, D * F, by simp [hD, hF], by simp only [map_add, map_mul]; rw [← hP, ← hQ']; ring⟩
      | neg y _ hy =>
        obtain ⟨P, D, hD, hP⟩ := hy
        exact ⟨-P, D, hD, by rw [map_neg, ← hP]; ring⟩
      | inv y _ hy =>
        obtain ⟨P, D, hD, hP⟩ := hy
        by_cases hy0 : y = 0
        · exact ⟨0, 1, by simp, by simp [hy0]⟩
        · refine ⟨D, P, ?_, ?_⟩
          · rw [← hP]; exact mul_ne_zero hy0 hD
          · rw [← hP, ← mul_assoc, inv_mul_cancel₀ hy0, one_mul]
      | mul y z _ _ hy hz =>
        obtain ⟨P, D, hD, hP⟩ := hy
        obtain ⟨Q, F, hF, hQ'⟩ := hz
        exact ⟨P * Q, D * F, by simp [hD, hF], by simp only [map_mul]; rw [← hP, ← hQ']; ring⟩
    have hCx := fun j => hC (x j) (hx j)
    choose P D hD hPD using hCx
    let Dt : Polynomial K₀ := ∏ j, D j
    have hDt : ev Dt ≠ 0 := by
      simp only [Dt, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j
    let P' : Fin n → Polynomial K₀ := fun j => P j * ∏ l ∈ Finset.univ.erase j, D l
    have hP' : ∀ j, x j * ev Dt = ev (P' j) := by
      intro j
      simp only [Dt, P', map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => ev (D l)) (Finset.mem_univ j), ← mul_assoc, hPD j]
    let N : ℕ := (Finset.univ.sup fun j => (P' j).natDegree) + 1
    have hN : ∀ j, (P' j).natDegree < N := fun j =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (P' j).natDegree) (Finset.mem_univ j))
    let y : Fin n × Fin N → K := fun i => (((P' i.1).coeff (i.2 : ℕ) : K₀) : K)
    have hev : ∀ j, ev (P' j) = ∑ m : Fin N, (c ^ (m : ℕ)) • y (j, m) := by
      intro j
      show Polynomial.eval₂ K₀.subtype (algebraMap k K c) (P' j) = _
      rw [Polynomial.eval₂_eq_sum_range' _ (hN j),
        ← Fin.sum_univ_eq_sum_range (fun m => K₀.subtype ((P' j).coeff m) * algebraMap k K c ^ m) N]
      refine Finset.sum_congr rfl fun m _ => ?_
      show K₀.subtype ((P' j).coeff (m : ℕ)) * algebraMap k K c ^ (m : ℕ) = (c ^ (m : ℕ)) • y (j, m)
      rw [Algebra.smul_def, map_pow, mul_comm] <;> rfl
    let E' : Subfield k := K₂.comap (algebraMap k K)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
    let b := Module.Basis.ofVectorSpace E' k
    obtain ⟨i₀, hi₀⟩ : ∃ i, b.coord i (cc j₀) ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hj₀ (b.forall_coord_eq_zero_iff.mp hne)
    let φ : k →ₗ[E'] E' := b.coord i₀
    let π : k →+ k := (E'.subtype : E' →+* k).toAddMonoidHom.comp φ.toAddMonoidHom
    have hπ : ∀ e a : k, algebraMap k K e ∈ K₂ → π (e * a) = e * π a := by
      intro e a he
      have h1 : φ ((⟨e, Subfield.mem_comap.mpr he⟩ : E') • a) = (⟨e, Subfield.mem_comap.mpr he⟩ : E') • φ a :=
        φ.map_smul _ _
      exact congrArg Subtype.val h1
    refine ⟨fun j => π (cc j), fun j => Subfield.mem_comap.mp (φ (cc j)).2, ?_, ?_⟩
    · intro h00
      apply hi₀
      have h01 : π (cc j₀) = 0 := congrFun h00 j₀
      exact Subtype.ext h01
    · have hs' : ∑ j, cc j • ev (P' j) = 0 := by
        have : ∑ j, cc j • ev (P' j) = (∑ j, cc j • x j) * ev Dt := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hP', smul_mul_assoc]
        rw [this, hs, zero_mul]
      have hs'' : ∑ i : Fin n × Fin N, (cc i.1 * c ^ (i.2 : ℕ)) • y i = 0 := by
        rw [Fintype.sum_prod_type, ← hs']
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hev j, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        exact (smul_smul (cc j) (c ^ (m : ℕ)) (y (j, m))).symm
      have tr : ∑ i : Fin n × Fin N, π (cc i.1 * c ^ (i.2 : ℕ)) • y i = 0 :=
        sum_map_smul_eq_zero_of_sum_smul_eq_zero h y (fun i => cc i.1 * c ^ (i.2 : ℕ)) (fun i => ((P' i.1).coeff (i.2 : ℕ)).2) hs'' π
          (fun e a he => hπ e a (h0 _ he))
      have hcm : ∀ (j : Fin n) (m : ℕ), π (cc j * c ^ m) = c ^ m * π (cc j) := fun j m => by
        rw [mul_comm]; exact hπ _ _ (by rw [map_pow]; exact K₂.pow_mem hγ m)
      have hfin' : ∑ j, π (cc j) • ev (P' j) = 0 := by
        rw [← tr, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hev j, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        show π (cc j) • (c ^ (m : ℕ)) • y (j, m) = π (cc j * c ^ (m : ℕ)) • y (j, m)
        rw [smul_smul, hcm, mul_comm]
      have hfin : (∑ j, π (cc j) • x j) * ev Dt = 0 := by
        rw [Finset.sum_mul, ← hfin']
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, hP']
      exact (mul_eq_zero.mp hfin).resolve_right hDt

theorem closure_union_image_mono (K₀ : Subfield K) {C C' : Finset k} (hCC : C ⊆ C') :
    Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k)) ≤
      Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C' : Set k)) := by
  refine Subfield.closure_mono ?_
  rintro z (hz | ⟨a, ha, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨a, Finset.mem_coe.mpr (hCC (Finset.mem_coe.mp ha)), rfl⟩

theorem isFieldOfDefinition_adjoin_finset_constants {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) (C : Finset k) :
    IsFieldOfDefinition vk (Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k))) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    have e : Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' ((∅ : Finset k) : Set k)) = K₀ := by
      rw [Finset.coe_empty, Set.image_empty, Set.union_empty, Subfield.closure_eq]
    rw [e]; exact h
  | insert c C _ ih =>
    have e : Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' ((insert c C : Finset k) : Set k)) =
        Subfield.closure (((Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k)) : Subfield K) : Set K) ∪
          {algebraMap k K c}) := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        rintro x (hx | ⟨a, ha, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hx)))
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
          · exact Subfield.subset_closure (Or.inr rfl)
          · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨a, Finset.mem_coe.mpr ha', rfl⟩)))
      · rw [Subfield.closure_le]
        rintro x (hx | hx)
        · exact closure_union_image_mono K₀ (Finset.subset_insert c C) hx
        · rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact Subfield.subset_closure (Or.inr ⟨c, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩)
    rw [e]; exact isFieldOfDefinition_adjoin_constant ih c

theorem exists_finset_mem_closure_union_image (K₀ : Subfield K) {x : K}
    (hx : x ∈ Subfield.closure ((K₀ : Set K) ∪ Set.range (algebraMap k K))) :
    ∃ C : Finset k, x ∈ Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k)) := by
  classical
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, rfl⟩
    · exact ⟨∅, Subfield.subset_closure (Or.inl hx)⟩
    · exact ⟨{a}, Subfield.subset_closure (Or.inr ⟨a, by simp, rfl⟩)⟩
  | one => exact ⟨∅, Subfield.one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨C₁, h₁⟩ := hx; obtain ⟨C₂, h₂⟩ := hy
    exact ⟨C₁ ∪ C₂, Subfield.add_mem _ (closure_union_image_mono K₀ Finset.subset_union_left h₁)
      (closure_union_image_mono K₀ Finset.subset_union_right h₂)⟩
  | neg x _ hx => obtain ⟨C₁, h₁⟩ := hx; exact ⟨C₁, Subfield.neg_mem _ h₁⟩
  | inv x _ hx => obtain ⟨C₁, h₁⟩ := hx; exact ⟨C₁, Subfield.inv_mem _ h₁⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C₁, h₁⟩ := hx; obtain ⟨C₂, h₂⟩ := hy
    exact ⟨C₁ ∪ C₂, Subfield.mul_mem _ (closure_union_image_mono K₀ Finset.subset_union_left h₁)
      (closure_union_image_mono K₀ Finset.subset_union_right h₂)⟩

theorem exists_finset_subset_mem_closure {T : Set K} {x : K} (hx : x ∈ Subfield.closure T) :
    ∃ F : Finset K, (F : Set K) ⊆ T ∧ x ∈ Subfield.closure (F : Set K) := by
  classical
  have mono : ∀ {F F' : Finset K}, F ⊆ F' → Subfield.closure (F : Set K) ≤ Subfield.closure (F' : Set K) :=
    fun hFF => Subfield.closure_mono (Finset.coe_subset.mpr hFF)
  have hun : ∀ {F F' : Finset K}, (F : Set K) ⊆ T → (F' : Set K) ⊆ T → ((F ∪ F' : Finset K) : Set K) ⊆ T := by
    intro F F' h h'; rw [Finset.coe_union]; exact Set.union_subset h h'
  induction hx using Subfield.closure_induction with
  | mem x hx => exact ⟨{x}, by simpa using hx, Subfield.subset_closure (by simp)⟩
  | one => exact ⟨∅, by simp, Subfield.one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F₁, g₁, h₁⟩ := hx; obtain ⟨F₂, g₂, h₂⟩ := hy
    exact ⟨F₁ ∪ F₂, hun g₁ g₂, Subfield.add_mem _ (mono Finset.subset_union_left h₁) (mono Finset.subset_union_right h₂)⟩
  | neg x _ hx => obtain ⟨F₁, g₁, h₁⟩ := hx; exact ⟨F₁, g₁, Subfield.neg_mem _ h₁⟩
  | inv x _ hx => obtain ⟨F₁, g₁, h₁⟩ := hx; exact ⟨F₁, g₁, Subfield.inv_mem _ h₁⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F₁, g₁, h₁⟩ := hx; obtain ⟨F₂, g₂, h₂⟩ := hy
    exact ⟨F₁ ∪ F₂, hun g₁ g₂, Subfield.mul_mem _ (mono Finset.subset_union_left h₁) (mono Finset.subset_union_right h₂)⟩

theorem exists_isFieldOfDefinition_adjoin_constants_and_mem {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) (H : Finset K) :
    ∃ C : Finset k, IsFieldOfDefinition vk (Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k))) ∧
      ∀ x ∈ H, x ∈ Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k)) := by
  classical
  have hall : ∀ x : K, ∃ C : Finset k, x ∈ Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k)) :=
    fun x => exists_finset_mem_closure_union_image K₀ (by rw [h.gen]; exact Subfield.mem_top x)
  choose Cx hCx using hall
  exact ⟨H.biUnion Cx, isFieldOfDefinition_adjoin_finset_constants h _, fun x hx =>
    closure_union_image_mono K₀ (Finset.subset_biUnion_of_mem Cx hx) (hCx x)⟩

theorem coeff_inv_mem {σ : Type} (L : Subfield K) {F : MvPowerSeries σ K} (hF : ∀ d, coeff d F ∈ L) :
    ∀ d, coeff d F⁻¹ ∈ L := by
  classical
  by_cases h0 : constantCoeff F = 0
  · intro d; rw [MvPowerSeries.inv_eq_zero.mpr h0, map_zero]; exact L.zero_mem
  · let F₀ : MvPowerSeries σ L := fun d => ⟨coeff d F, hF d⟩
    have hm : MvPowerSeries.map L.subtype F₀ = F := by
      ext d
      rw [coeff_map]
      rfl
    have hc : constantCoeff F₀ ≠ 0 := by
      intro h; apply h0; rw [← hm, constantCoeff_map, h, map_zero]
    have e1 : MvPowerSeries.map L.subtype F₀⁻¹ * F = 1 := by
      conv_lhs => rw [← hm]
      rw [← map_mul, MvPowerSeries.inv_mul_cancel _ hc, map_one]
    intro d
    rw [← (MvPowerSeries.eq_inv_iff_mul_eq_one h0).mpr e1, coeff_map]
    exact (coeff d F₀⁻¹).2

def coeffStabilizerSubfield {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : ∀ f, constantCoeff (τ f) = f) (L : Subfield K) :
    Subfield K where
  carrier := {f | ∀ d, coeff d (τ f) ∈ L}
  mul_mem' := by
    classical
    intro a b ha hb d
    show coeff d (τ (a * b)) ∈ L
    rw [map_mul, coeff_mul]
    exact L.sum_mem fun q _ => L.mul_mem (ha _) (hb _)
  one_mem' := by
    classical
    intro d
    show coeff d (τ 1) ∈ L
    rw [map_one, coeff_one]; split_ifs
    · exact L.one_mem
    · exact L.zero_mem
  add_mem' := by
    intro a b ha hb d
    show coeff d (τ (a + b)) ∈ L
    rw [map_add, map_add]; exact L.add_mem (ha d) (hb d)
  zero_mem' := by
    intro d
    show coeff d (τ 0) ∈ L
    rw [map_zero, map_zero]; exact L.zero_mem
  neg_mem' := by
    intro a ha d
    show coeff d (τ (-a)) ∈ L
    rw [map_neg, map_neg]; exact L.neg_mem (ha d)
  inv_mem' := by
    intro a ha d
    show coeff d (τ a⁻¹) ∈ L
    by_cases h0 : a = 0
    · rw [h0, inv_zero, map_zero, map_zero]; exact L.zero_mem
    · have e : τ a⁻¹ = (τ a)⁻¹ :=
        (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hτ a]; exact h0)).mpr
          (by rw [← map_mul, inv_mul_cancel₀ h0, map_one])
      rw [e]; exact coeff_inv_mem L ha d

theorem mem_coeffStabilizerSubfield {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {hτ : ∀ f, constantCoeff (τ f) = f} {L : Subfield K}
    {f : K} : f ∈ coeffStabilizerSubfield τ hτ L ↔ ∀ d, coeff d (τ f) ∈ L := Iff.rfl

theorem mapsFieldOfDefinitionToPowerSeries_of_generators {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : ∀ f, constantCoeff (τ f) = f) {L : Subfield K}
    (hL : IsFieldOfDefinition vk L) (T : Set K) (hT : L ≤ Subfield.closure T) (h : ∀ f ∈ T, ∀ d, coeff d (τ f) ∈ L) :
    MapsFieldOfDefinitionToPowerSeries vk τ :=
  ⟨L, hL, fun f hf => mem_coeffStabilizerSubfield.mp
    (((Subfield.closure_le (t := coeffStabilizerSubfield τ hτ L)).mpr fun f hf => mem_coeffStabilizerSubfield.mpr (h f hf)) (hT hf))⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
