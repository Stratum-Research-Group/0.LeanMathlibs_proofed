import Foliation.AllRanks.Local.Splitting.ConnectionLatticeStatements

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Statement Splitting Matrix

section
variable {Ω : Type u} [NormedField Ω] {q : ℕ}

theorem vecMul_eq_sum_rows {d : ℕ} (c : Fin d → Ω) (M : Matrix (Fin d) (Fin q) Ω) : c ᵥ* M = ∑ i, c i • M i := by
  funext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem mul_row_eq_vecMul {d : ℕ} (A : Matrix (Fin d) (Fin q) Ω) (B : Matrix (Fin q) (Fin q) Ω) (i : Fin d) :
    (A * B) i = A i ᵥ* B := by
  funext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

noncomputable def mulInvLinearEquiv (P : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det) : (Fin q → Ω) ≃ₗ[Ω] (Fin q → Ω) where
  toFun w := w ᵥ* P⁻¹
  invFun w := w ᵥ* P
  map_add' a b := by simp [Matrix.add_vecMul]
  map_smul' c a := by simp [Matrix.smul_vecMul]
  left_inv w := by simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hP]
  right_inv w := by simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP]

def IsSaturatedFamily (V : Submodule Ω (Fin q → Ω)) (d : ℕ) (F : Fin d → Fin q → Ω) (J : Fin d → Fin q) : Prop :=
  Function.Injective J ∧ (∀ i, F i ∈ V) ∧ (∀ i j, ‖F i j‖ ≤ 1) ∧ (∀ i i', F i (J i') = if i = i' then 1 else 0)

theorem isSaturatedFamily_sum_apply_pivot {V : Submodule Ω (Fin q → Ω)} {d : ℕ} {F : Fin d → Fin q → Ω} {J : Fin d → Fin q}
    (h : IsSaturatedFamily V d F J) (g : Fin d → Ω) (i0 : Fin d) : (∑ i, g i • F i) (J i0) = g i0 := by
  simp [Finset.sum_apply, h.2.2.2]

variable [IsUltrametricDist Ω]

theorem norm_sub_le_max_of_ultrametric (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem isSaturatedFamily_succ {V : Submodule Ω (Fin q → Ω)} {d : ℕ} {F : Fin d → Fin q → Ω} {J : Fin d → Fin q}
    (h : IsSaturatedFamily V d F J) (hd : d < Module.finrank Ω V) : ∃ F' J', IsSaturatedFamily V (d + 1) F' J' := by
  obtain ⟨hJ, hFV, hFI, hFd⟩ := h
  have hle : Submodule.span Ω (Set.range F) ≤ V := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hFV i)
  have hne : Submodule.span Ω (Set.range F) ≠ V := by
    intro heq
    have := finrank_range_le_card (R := Ω) F
    unfold Set.finrank at this
    rw [heq, Fintype.card_fin] at this
    omega
  obtain ⟨b, hbV, hbS⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  set b' : Fin q → Ω := b - ∑ i, b (J i) • F i with hb'
  have hb'V : b' ∈ V := V.sub_mem hbV (V.sum_mem fun i _ => V.smul_mem _ (hFV i))
  have hb'J : ∀ i0, b' (J i0) = 0 := by
    intro i0
    rw [hb', Pi.sub_apply, isSaturatedFamily_sum_apply_pivot ⟨hJ, hFV, hFI, hFd⟩, sub_self]
  have hb'0 : b' ≠ 0 := by
    intro h0
    apply hbS
    have : b = ∑ i, b (J i) • F i := sub_eq_zero.1 h0
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨j1, hj1⟩ : ∃ j, b' j ≠ 0 := by
    by_contra hc; push Not at hc; exact hb'0 (funext hc)
  obtain ⟨j0, -, hj0max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖b' j‖) ⟨j1, Finset.mem_univ _⟩
  have hj0 : b' j0 ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (norm_pos_iff.2 hj1) (hj0max j1 (Finset.mem_univ _)))
  have hj0J : ∀ i, J i ≠ j0 := fun i hi => hj0 (hi ▸ hb'J i)
  set f : Fin q → Ω := (b' j0)⁻¹ • b' with hf
  have hfj0 : f j0 = 1 := by simp [hf, hj0]
  have hfJ : ∀ i, f (J i) = 0 := by intro i; simp [hf, hb'J]
  have hfI : ∀ j, ‖f j‖ ≤ 1 := by
    intro j; simp only [hf, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hj0), _root_.mul_one]; exact hj0max j (Finset.mem_univ _)
  have hfV : f ∈ V := V.smul_mem _ hb'V
  refine ⟨Fin.snoc (α := fun _ => Fin q → Ω) (fun i => F i - F i j0 • f) f,
    Fin.snoc (α := fun _ => Fin q) J j0, ?_, ?_, ?_, ?_⟩
  · intro a a' haa
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast b => simp at haa; exact absurd haa.symm (hj0J b)
    | cast a =>
      induction a' using Fin.lastCases with
      | last => simp at haa; exact absurd haa (hj0J a)
      | cast b => simp at haa; rw [hJ haa]
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hfV
    | cast a => simpa using V.sub_mem (hFV a) (V.smul_mem _ hfV)
  · intro i j
    induction i using Fin.lastCases with
    | last => simpa using hfI j
    | cast a =>
      simp only [Fin.snoc_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine (norm_sub_le_max_of_ultrametric _ _).trans (max_le (hFI a j) ?_)
      rw [norm_mul]; exact mul_le_one₀ (hFI a j0) (norm_nonneg _) (hfI j)
  · intro i i'
    induction i using Fin.lastCases with
    | last =>
      induction i' using Fin.lastCases with
      | last => simp [hfj0]
      | cast b => simp [hfJ, (Fin.castSucc_lt_last b).ne']
    | cast a =>
      induction i' using Fin.lastCases with
      | last => simp [hfj0, (Fin.castSucc_lt_last a).ne]
      | cast b => simp [hfJ, hFd]

theorem exists_isSaturatedFamily (V : Submodule Ω (Fin q → Ω)) : ∀ d, d ≤ Module.finrank Ω V → ∃ F J, IsSaturatedFamily V d F J
  | 0, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | d + 1, h => by
    obtain ⟨F, J, hs⟩ := exists_isSaturatedFamily V d (by omega)
    exact isSaturatedFamily_succ hs (by omega)

theorem isSaturatedFamily_eq_sum {V : Submodule Ω (Fin q → Ω)} {d : ℕ} {F : Fin d → Fin q → Ω} {J : Fin d → Fin q}
    (h : IsSaturatedFamily V d F J) (hd : Module.finrank Ω V = d) (w : Fin q → Ω) (hw : w ∈ V) :
    w = ∑ i, w (J i) • F i := by
  have hli : LinearIndependent Ω F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    have := congrFun hg (J i0)
    rwa [isSaturatedFamily_sum_apply_pivot h, Pi.zero_apply] at this
  have hle : Submodule.span Ω (Set.range F) ≤ V := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h.2.1 i)
  have heq : Submodule.span Ω (Set.range F) = V :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, Fintype.card_fin, hd])
  rw [← heq] at hw
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hw
  have hcJ : ∀ i0, c i0 = w (J i0) := fun i0 => by rw [← hc, isSaturatedFamily_sum_apply_pivot h]
  rw [← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [hcJ i, ← hc]

end

theorem latticeInterSubspace_basis (Ω : Type u) [NormedField Ω] : LatticeInterSubspaceSummand Ω := by
  intro hU q P hP M'
  let eP := mulInvLinearEquiv P hP
  have heP : ∀ w, eP w = w ᵥ* P⁻¹ := fun w => rfl
  have heP' : ∀ w, eP.symm w = w ᵥ* P := fun w => rfl
  set V := M'.map (eP : (Fin q → Ω) →ₗ[Ω] (Fin q → Ω)) with hV
  have hdim : Module.finrank Ω V = Module.finrank Ω M' := LinearEquiv.finrank_map_eq eP M'
  set d := Module.finrank Ω M' with hd
  obtain ⟨F, J, hJ, hFV, hFI, hFd⟩ := exists_isSaturatedFamily V d hdim.ge
  have hsat : IsSaturatedFamily V d F J := ⟨hJ, hFV, hFI, hFd⟩
  have hspan := isSaturatedFamily_eq_sum hsat hdim
  let Fm : Matrix (Fin d) (Fin q) Ω := F
  have hEi : ∀ i, eP ((Fm * P) i) = F i := by
    intro i; rw [mul_row_eq_vecMul, heP, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP, Matrix.vecMul_one]

  have hK : Fintype.card {j : Fin q // j ∉ Set.range J} = q - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective hJ, Fintype.card_fin]
  let e : Fin (q - d) ≃ {j : Fin q // j ∉ Set.range J} := (Fintype.equivFinOfCardEq hK).symm
  let F2m : Matrix (Fin (q - d)) (Fin q) Ω := fun r => Pi.single (e r).1 1
  have hE2i : ∀ r, eP ((F2m * P) r) = F2m r := by
    intro r; rw [mul_row_eq_vecMul, heP, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP, Matrix.vecMul_one]
  refine ⟨Fm * P, ⟨?_, ?_, ?_, ?_⟩, ⟨F2m * P, ?_, ?_⟩, ?_⟩
  ·
    intro i
    obtain ⟨u, hu, hue⟩ := Submodule.mem_map.1 (hFV i)
    have : u = (Fm * P) i := by
      apply eP.injective
      rw [hEi]; exact hue
    rw [← this]; exact hu
  ·
    show LinearIndependent Ω (fun i => (Fm * P) i)
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    have := congrArg eP hg
    rw [map_sum, _root_.map_zero] at this
    simp only [_root_.map_smul, hEi] at this
    have h2 := congrFun this (J i0)
    rwa [isSaturatedFamily_sum_apply_pivot hsat, Pi.zero_apply] at h2
  ·
    intro i
    show IsIntegralVector ((Fm * P) i ᵥ* P⁻¹)
    rw [← heP, hEi]; exact hFI i
  ·
    intro w hw hwL
    have hw' : eP w ∈ V := Submodule.mem_map_of_mem hw
    refine ⟨fun i => eP w (J i), fun i => hwL (J i), ?_⟩
    have h1 := hspan _ hw'
    calc w = eP.symm (eP w) := (eP.symm_apply_apply w).symm
      _ = (∑ i, eP w (J i) • F i) ᵥ* P := by rw [heP', ← h1]
      _ = (fun i => eP w (J i)) ᵥ* (Fm * P) := by
        rw [← Matrix.vecMul_vecMul]; congr 1; exact (vecMul_eq_sum_rows _ _).symm
  · intro r
    show IsIntegralVector ((F2m * P) r ᵥ* P⁻¹)
    rw [← heP, hE2i]
    intro j
    simp only [F2m, Pi.single_apply]
    split_ifs <;> simp
  · intro w hwL
    set w' := eP w with hw'
    have hwI : IsIntegralVector w' := hwL
    let c2 : Fin (q - d) → Ω := fun r => w' (e r).1 - ∑ i, w' (J i) * F i (e r).1
    have hid : w' = (fun i => w' (J i)) ᵥ* Fm + c2 ᵥ* F2m := by
      funext j
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fm, F2m, Pi.single_apply, mul_ite, _root_.mul_one, MulZeroClass.mul_zero]
      by_cases hj : j ∈ Set.range J
      · obtain ⟨i0, rfl⟩ := hj
        have hne : ∀ r, J i0 ≠ (e r).1 := fun r h => (e r).2 ⟨i0, h⟩
        simp [hFd, hne]
      · have hsum : (∑ r, if j = (e r).1 then c2 r else 0) = c2 (e.symm ⟨j, hj⟩) := by
          rw [Finset.sum_eq_single (e.symm ⟨j, hj⟩)]
          · simp
          · intro r _ hr
            have : j ≠ (e r).1 := by
              intro hjr
              apply hr
              rw [Equiv.eq_symm_apply]
              exact Subtype.ext hjr.symm
            simp [this]
          · simp
        rw [hsum]
        simp [c2]
    refine ⟨fun i => w' (J i), c2, fun i => hwI (J i), ?_, ?_⟩
    · intro r
      refine (norm_sub_le_max_of_ultrametric _ _).trans (max_le (hwI _) ?_)
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      rw [norm_mul]; exact mul_le_one₀ (hwI _) (norm_nonneg _) (hFI _ _)
    · calc w = eP.symm w' := (eP.symm_apply_apply w).symm
        _ = ((fun i => w' (J i)) ᵥ* Fm + c2 ᵥ* F2m) ᵥ* P := by rw [heP', ← hid]
        _ = _ := by rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
  ·
    intro w hw c hc t
    have hcoord : ∀ i, (w ᵥ* P⁻¹) (J i) = c i := by
      intro i
      rw [← heP, hc, heP, Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one,
        vecMul_eq_sum_rows, isSaturatedFamily_sum_apply_pivot hsat]
    exact ⟨fun h i => hcoord i ▸ h (J i), fun h i => hcoord i ▸ h (J i)⟩

end Foliation.AllRanks.Local.Splitting
