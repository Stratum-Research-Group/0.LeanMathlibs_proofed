import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def FieldOfDefinitionExtendsToCube : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ), IsCubeVariables i v N → ∀ K₀ : Subfield K, IsFieldOfDefinition vk K₀ →
  ∃ K₀' : Subfield K', IsFieldOfDefinition vk K₀' ∧ (∀ f ∈ K₀, i f ∈ K₀') ∧ ∀ a, v a ∈ K₀'

namespace LinearIndepFieldOfDefinition
variable {vk}
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_nontrivial_sum_smul_eq_zero_of_finset {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) {T : Type} (s : Finset T) (x : T → K) (c : T → k)
    (hx : ∀ t ∈ s, x t ∈ K₀) (hc : ∃ t ∈ s, c t ≠ 0) (hs : ∑ t ∈ s, c t • x t = 0) :
    ∃ c' : T → k, (∀ t ∈ s, algebraMap k K (c' t) ∈ K₀) ∧ (∃ t ∈ s, c' t ≠ 0) ∧ ∑ t ∈ s, c' t • x t = 0 := by
  classical
  let σ : s ≃ Fin s.card := s.equivFin
  obtain ⟨c', h1, h2, h3⟩ := h.ld s.card (fun j => x (σ.symm j)) (fun j => c (σ.symm j)) (fun j => hx _ (σ.symm j).2)
    (by
      obtain ⟨t, ht, hct⟩ := hc
      intro h0; apply hct; simpa using congrFun h0 (σ ⟨t, ht⟩))
    (by
      rw [← hs, ← Finset.sum_coe_sort s]
      exact Equiv.sum_comp σ.symm (fun t : s => c t • x t))
  refine ⟨fun t => if ht : t ∈ s then c' (σ ⟨t, ht⟩) else 0, fun t ht => by simpa [ht] using h1 _, ?_, ?_⟩
  · by_contra hne
    push Not at hne
    apply h2; funext j
    have := hne _ (σ.symm j).2
    simpa using this
  · rw [← h3, ← Finset.sum_coe_sort s]
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp

def LinearIndepOverFieldOfDefinition (K₀ : Subfield K) {T : Type} (s : Finset T) (e : T → k) : Prop :=
  ∀ g : T → k, (∀ t ∈ s, algebraMap k K (g t) ∈ K₀) → ∑ t ∈ s, g t * e t = 0 → ∀ t ∈ s, g t = 0

theorem LinearIndepOverFieldOfDefinition.ne_zero {K₀ : Subfield K} {T : Type} {s : Finset T} {e : T → k} (he : LinearIndepOverFieldOfDefinition K₀ s e) {t₀ : T} (ht₀ : t₀ ∈ s) :
    e t₀ ≠ 0 := by
  classical
  intro h0
  have := he (fun t => if t = t₀ then 1 else 0) (fun t _ => by split_ifs <;> simp [K₀.one_mem, K₀.zero_mem])
    (by simp [Finset.sum_ite_eq', ht₀, h0]) t₀ ht₀
  simp at this

theorem eq_zero_of_sum_smul_eq_zero {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) {T : Type} [DecidableEq T] : ∀ (n : ℕ) (s : Finset T), s.card = n →
    ∀ e : T → k, LinearIndepOverFieldOfDefinition K₀ s e → ∀ b : T → K, (∀ t ∈ s, b t ∈ K₀) → ∑ t ∈ s, e t • b t = 0 → ∀ t ∈ s, b t = 0 := by
  intro n
  induction n with
  | zero =>
    intro s hs e he b hb h0 t ht
    rw [Finset.card_eq_zero] at hs
    simp [hs] at ht
  | succ n ih =>
    intro s hs e he b hb h0
    obtain ⟨t₁, ht₁⟩ : s.Nonempty := by rw [← Finset.card_pos, hs]; omega
    obtain ⟨μ, hμ, ⟨t₀, ht₀, hμ₀⟩, hμs⟩ := exists_nontrivial_sum_smul_eq_zero_of_finset h s b e hb ⟨t₁, ht₁, he.ne_zero ht₁⟩ h0
    set s' := s.erase t₀
    have hs' : s'.card = n := by rw [Finset.card_erase_of_mem ht₀, hs]; rfl
    have hE : ∑ t ∈ s', e t • b t = -(e t₀ • b t₀) := by
      have := Finset.add_sum_erase s (fun t => e t • b t) ht₀
      rw [h0] at this; linear_combination this
    have hM : ∑ t ∈ s', μ t • b t = -(μ t₀ • b t₀) := by
      have := Finset.add_sum_erase s (fun t => μ t • b t) ht₀
      rw [hμs] at this; linear_combination this
    have hrest := ih s' hs' (fun t => e t - e t₀ * μ t / μ t₀)
      (by
        intro g hg hsum
        let G : T → k := fun t => if t = t₀ then -(∑ t' ∈ s', g t' * μ t') / μ t₀ else g t
        have hG := he G
          (by
            intro t ht
            by_cases htt : t = t₀
            · simp only [G, htt, if_true, map_div₀, map_neg, map_sum, map_mul]
              exact K₀.div_mem (K₀.neg_mem (K₀.sum_mem fun t' ht' =>
                K₀.mul_mem (hg t' ht') (hμ t' (Finset.mem_of_mem_erase ht')))) (hμ t₀ ht₀)
            · simp only [G, htt, if_false]
              exact hg t (Finset.mem_erase.mpr ⟨htt, ht⟩))
          (by
            rw [← Finset.add_sum_erase s _ ht₀]
            have : ∑ t ∈ s', G t * e t = ∑ t ∈ s', g t * e t := Finset.sum_congr rfl fun t ht => by
              simp [G, (Finset.mem_erase.mp ht).1]
            rw [this]
            simp only [G, if_true]
            have h2 : ∑ t ∈ s', g t * (e t - e t₀ * μ t / μ t₀) =
                ∑ t ∈ s', g t * e t - (e t₀ / μ t₀) * ∑ t' ∈ s', g t' * μ t' := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              ring
            rw [hsum] at h2
            linear_combination -h2)
        intro t ht
        have := hG t (Finset.mem_of_mem_erase ht)
        simpa [G, (Finset.mem_erase.mp ht).1] using this)
      b (fun t ht => hb t (Finset.mem_of_mem_erase ht))
      (by
        have h3 : ∑ t ∈ s', (e t - e t₀ * μ t / μ t₀) • b t =
            ∑ t ∈ s', e t • b t - (e t₀ / μ t₀) • ∑ t ∈ s', μ t • b t := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [sub_smul, smul_smul]
          congr 2
          ring
        rw [h3, hE, hM, smul_neg, smul_smul, div_mul_cancel₀ _ hμ₀]
        simp)
    intro t ht
    by_cases htt : t = t₀
    · subst htt
      have hz : e t • b t = 0 := by
        have := hrest
        have hsum0 : ∑ t' ∈ s', e t' • b t' = 0 :=
          Finset.sum_eq_zero fun t' ht' => by rw [this t' ht', smul_zero]
        rw [hsum0] at hE
        exact neg_eq_zero.mp hE.symm
      exact (smul_eq_zero.mp hz).resolve_left (he.ne_zero ht)
    · exact hrest t (Finset.mem_erase.mpr ⟨htt, ht⟩)

theorem exists_ne_zero_sum_smul_eq_zero_of_matrix {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) {n : ℕ} {M : Type} (a : Fin n → M → K) (c : Fin n → k)
    (ha : ∀ j m, a j m ∈ K₀) (hc : c ≠ 0) (hs : ∀ m, ∑ j, c j • a j m = 0) :
    ∃ c' : Fin n → k, (∀ j, algebraMap k K (c' j) ∈ K₀) ∧ c' ≠ 0 ∧ ∀ m, ∑ j, c' j • a j m = 0 := by
  classical
  let E : Subfield k := K₀.comap (algebraMap k K)
  let V := Submodule.span E (Set.range c)
  have : FiniteDimensional E V := FiniteDimensional.span_of_finite E (Set.finite_range c)
  let bs := Module.finBasis E V
  have hmem : ∀ j, c j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  let lam : Fin n → Fin (Module.finrank E V) → E := fun j t => bs.repr ⟨c j, hmem j⟩ t
  have hrep : ∀ j, c j = ∑ t, (lam j t : k) * (bs t : k) := by
    intro j
    calc c j = ((⟨c j, hmem j⟩ : V) : k) := rfl
      _ = _ := (congrArg Subtype.val (bs.sum_repr ⟨c j, hmem j⟩)).symm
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
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  obtain ⟨t₀, ht₀⟩ : ∃ t, lam j₀ t ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hj₀
    rw [hrep j₀]
    simp [hne]
  refine ⟨fun j => (lam j t₀ : k), fun j => Subfield.mem_comap.mp (lam j t₀).2, ?_, ?_⟩
  · intro h0
    apply ht₀
    exact Subtype.ext (by simpa using congrFun h0 j₀)
  · intro m
    have key : ∑ t, (bs t : k) • (∑ j, (lam j t : k) • a j m) = 0 := by
      rw [← hs m]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hrep j, Finset.sum_smul]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [mul_comm]
    have := eq_zero_of_sum_smul_eq_zero h _ Finset.univ rfl (fun t => (bs t : k)) hLIE (fun t => ∑ j, (lam j t : k) • a j m)
      (fun t _ => K₀.sum_mem fun j _ => by
        rw [Algebra.smul_def]
        exact K₀.mul_mem (Subfield.mem_comap.mp (lam j t).2) (ha j m)) key t₀ (Finset.mem_univ _)
    exact this

end LinearIndepFieldOfDefinition

theorem isFieldOfDefinition_cube {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type) [Fintype ι]
    (v : ι → K') (N : ι → ℕ) (hQ : IsCubeVariables i v N) (K₀ : Subfield K) (hK₀ : IsFieldOfDefinition vk K₀) :
    IsFieldOfDefinition vk (Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v)) := by
  classical
  let K₀' : Subfield K' := Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v)
  have hi : ∀ f ∈ K₀, i f ∈ K₀' := fun f hf => Subfield.subset_closure (Or.inl ⟨f, hf, rfl⟩)
  have hv : ∀ a, v a ∈ K₀' := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have halg : ∀ c : k, algebraMap k K c ∈ K₀ → algebraMap k K' c ∈ K₀' := fun c hc => by
    rw [← i.commutes]; exact hi _ hc
  show IsFieldOfDefinition vk K₀'
  refine ⟨?fg, ?gen, ?ld⟩
  case fg =>
    obtain ⟨S, hS⟩ := hK₀.fg
    refine ⟨S.image i ∪ Finset.univ.image v, le_antisymm ?_ ?_⟩
    · rw [Subfield.closure_le]
      rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
      · have : K₀ ≤ (Subfield.closure (algebraMap k K' '' (DiscretelyValuedBaseSubfield.E₀ vk : Set k) ∪
            ((S.image i ∪ Finset.univ.image v : Finset K') : Set K'))).comap (i : K →+* K') := by
          rw [hS, Subfield.closure_le]
          rintro y (⟨e, he, rfl⟩ | hy)
          · exact Subfield.subset_closure (Or.inl ⟨e, he, (i.commutes e).symm⟩)
          · exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))))
        exact this hf
      · exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
    · rw [Subfield.closure_le]
      rintro x (⟨e, he, rfl⟩ | hx)
      · apply halg; rw [hS]; exact Subfield.subset_closure (Or.inl ⟨e, he, rfl⟩)
      · simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        rcases hx with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
        · apply hi; rw [hS]; exact Subfield.subset_closure (Or.inr hy)
        · exact hv a
  case gen =>
    rw [eq_top_iff]
    have hKi : ∀ x : K, i x ∈ Subfield.closure ((K₀' : Set K') ∪ Set.range (algebraMap k K')) := by
      intro x
      have : Subfield.closure ((K₀ : Set K) ∪ Set.range (algebraMap k K)) ≤
          (Subfield.closure ((K₀' : Set K') ∪ Set.range (algebraMap k K'))).comap (i : K →+* K') := by
        rw [Subfield.closure_le]
        rintro y (hy | ⟨c, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (hi y hy))
        · exact Subfield.subset_closure (Or.inr ⟨c, (i.commutes c).symm⟩)
      exact this (by rw [hK₀.gen]; exact Subfield.mem_top x)
    have htop : (⊤ : Subfield K') = (IntermediateField.adjoin k (Set.range i ∪ Set.range v)).toSubfield := by
      rw [hQ.2.2, IntermediateField.top_toSubfield]
    rw [htop, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | (⟨y, rfl⟩ | ⟨a, rfl⟩))
    · exact Subfield.subset_closure (Or.inr ⟨c, rfl⟩)
    · exact hKi y
    · exact Subfield.subset_closure (Or.inl (hv a))
  case ld =>
    intro n x c hx hc hs
    let ev : MvPolynomial ι K₀ →+* K' := MvPolynomial.eval₂Hom ((i : K →+* K').comp K₀.subtype) v
    have hC : ∀ y ∈ K₀', ∃ P D : MvPolynomial ι K₀, ev D ≠ 0 ∧ y * ev D = ev P := by
      intro y hy
      induction hy using Subfield.closure_induction with
      | mem y hy =>
        rcases hy with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨MvPolynomial.C ⟨f, hf⟩, 1, by simp, by simp [ev]⟩
        · exact ⟨MvPolynomial.X a, 1, by simp, by simp [ev]⟩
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
    let Dt : MvPolynomial ι K₀ := ∏ j, D j
    have hDt : ev Dt ≠ 0 := by
      simp only [Dt, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j
    let P' : Fin n → MvPolynomial ι K₀ := fun j => P j * ∏ l ∈ Finset.univ.erase j, D l
    have hP' : ∀ j, x j * ev Dt = ev (P' j) := by
      intro j
      simp only [Dt, P', map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => ev (D l)) (Finset.mem_univ j), ← mul_assoc, hPD j]
    have hD' : ∀ c : Fin n → k, ∑ j, c j • ev (P' j) = 0 →
        ∀ m, ∑ j, c j • (((P' j).coeff m : K₀) : K) = 0 := by
      intro c hc0 m
      let QK : MvPolynomial ι K :=
        ∑ j, MvPolynomial.C (algebraMap k K (c j)) * MvPolynomial.map K₀.subtype (P' j)
      let ψ : K →+* i.fieldRange :=
        { toFun := fun x => ⟨i x, (AlgHom.mem_fieldRange).mpr ⟨x, rfl⟩⟩
          map_one' := by ext; simp
          map_mul' := by intros; ext; simp
          map_zero' := by ext; simp
          map_add' := by intros; ext; simp }
      have hev : MvPolynomial.aeval v (MvPolynomial.map ψ QK) = 0 := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        have hc : (algebraMap i.fieldRange K').comp ψ = (i : K →+* K') := by ext; rfl
        rw [hc, ← hc0]
        simp only [QK, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, ← i.commutes]
        rfl
      have h0 : MvPolynomial.map ψ QK = 0 := (algebraicIndependent_iff.mp hQ.2.1) _ hev
      have h1 : QK = 0 := MvPolynomial.map_injective ψ ψ.injective (by rw [h0, map_zero])
      have h2 := congrArg (MvPolynomial.coeff m) h1
      simp only [QK, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
        MvPolynomial.coeff_zero_apply] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hs' : ∑ j, c j • ev (P' j) = 0 := by
      have : ∑ j, c j • ev (P' j) = (∑ j, c j • x j) * ev Dt := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hP', smul_mul_assoc]
      rw [this, hs, zero_mul]
    obtain ⟨c', hc'K, hc'0, hc'm⟩ := LinearIndepFieldOfDefinition.exists_ne_zero_sum_smul_eq_zero_of_matrix hK₀ (M := ι →₀ ℕ)
      (fun j m => (((P' j).coeff m : K₀) : K)) c (fun j m => ((P' j).coeff m).2) hc (hD' c hs')
    refine ⟨c', fun j => halg _ (hc'K j), hc'0, ?_⟩
    have hzero : ∑ j, MvPolynomial.C (⟨algebraMap k K (c' j), hc'K j⟩ : K₀) * P' j = 0 := by
      ext m
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply]
      have := hc'm m
      simpa [Algebra.smul_def] using this
    have hev0 := congrArg ev hzero
    simp only [map_sum, map_mul, map_zero] at hev0
    have hfin : (∑ j, c' j • x j) * ev Dt = 0 := by
      rw [Finset.sum_mul, ← hev0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, hP', Algebra.smul_def, ← i.commutes]
      simp [ev]
    exact (mul_eq_zero.mp hfin).resolve_right hDt

theorem fieldOfDefinitionExtendsToCube : FieldOfDefinitionExtendsToCube vk := fun i ι _ v N hQ K₀ hK₀ =>
  ⟨_, isFieldOfDefinition_cube vk i ι v N hQ K₀ hK₀, fun f hf => Subfield.subset_closure (Or.inl ⟨f, hf, rfl⟩),
    fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
