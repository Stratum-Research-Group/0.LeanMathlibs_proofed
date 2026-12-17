import Desingularization.ReductionOrder.BijectiveSubst
import Desingularization.ReductionOrder.IteratedDerivationPowers

open MvPowerSeries

namespace Desingularization.NilpotentDerivations.OrderFiltration

section
variable {O : Type*} [CommRing O] (p : ℕ) [hp : Fact p.Prime] [CharP O p]
  {σ : Type*} [Fintype σ] [DecidableEq σ]
  (v : Derivation O (MvPowerSeries σ O) (MvPowerSeries σ O)) (i : σ)

lemma subst_zero_of_hasSubst {a : σ → MvPowerSeries σ O} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries σ O) = 0 := by
  rw [← substAlgHom_apply ha, map_zero]

lemma exists_eq_add_mul_of_map_eq_one (h : MvPowerSeries σ O) (hh : v h = 1) (hnil : ∀ f, (⇑v)^[p] f = 0)
    (f : MvPowerSeries σ O) : ∃ w R : MvPowerSeries σ O, v w = 0 ∧ f = w + h * R := by
  obtain ⟨c, hc, hcf⟩ := exists_eq_sum_range_mul_pow_of_iterate_eq_zero v p h hh p le_rfl f (hnil f)
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
  refine ⟨c 0, ∑ a ∈ Finset.range n, c (a + 1) * h ^ a, hc 0, ?_⟩
  have e : ∀ a, c (a + 1) * h ^ (a + 1) = h * (c (a + 1) * h ^ a) := fun a => by ring
  rw [hcf, hn, Finset.sum_range_succ', Finset.mul_sum]
  simp only [e, pow_zero, mul_one]
  ring

theorem exists_kernel_eq_range_subst_of_iterate_eq_zero (hnil : ∀ f, (⇑v)^[p] f = 0) (hu : IsUnit (v (X i))) :
    ∃ (h : MvPowerSeries σ O) (w : σ → MvPowerSeries σ O), v h = 1 ∧ constantCoeff h = 0 ∧
      (∀ j, constantCoeff (w j) = 0) ∧ w i = h ^ p ∧
      (∀ f, v f = 0 ↔ ∃ g : MvPowerSeries σ O, f = subst w g) ∧
      (∀ g : MvPowerSeries σ O, subst w g = (0 : MvPowerSeries σ O) → g = 0) ∧
      ∀ f, ∃ c : Fin p → MvPowerSeries σ O, (∀ a, v (c a) = 0) ∧ f = ∑ a, c a * h ^ (a : ℕ) := by
  obtain ⟨q, hq⟩ := exists_map_X_mul_eq_one p v i hnil hu
  obtain ⟨h, hh_def⟩ : ∃ h, h = X i * q := ⟨_, rfl⟩
  have hvh : v h = 1 := by rw [hh_def]; exact hq
  have hh0 : HasOrderGE 1 h := by rw [hh_def]; exact hasOrderGE_mul_right (hasOrderGE_X i) q
  have hconst_h : constantCoeff h = 0 := (hasOrderGE_one_iff _).mp hh0
  obtain ⟨c, hc⟩ : ∃ c : σ → O, ∀ k, c k = constantCoeff (v (X k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = constantCoeff q := ⟨_, rfl⟩
  have hlam1 : lam * c i = 1 := by
    have := congrArg constantCoeff hq
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, constantCoeff_X, zero_mul,
      zero_add, map_one] at this
    rw [hlam, hc]; exact this
  choose w R hw hwR using fun j => exists_eq_add_mul_of_map_eq_one p v h hvh hnil (X j)
  have hw0 : ∀ j, constantCoeff (w j) = 0 := fun j => by
    have := congrArg constantCoeff (hwR j)
    rw [map_add, map_mul, hconst_h, zero_mul, add_zero, constantCoeff_X] at this
    exact this.symm
  have hR : ∀ j, constantCoeff (R j) = c j := fun j => by
    have := congrArg (fun f => constantCoeff (v f)) (hwR j)
    simp only [map_add, hw j, zero_add, Derivation.leibniz, hvh, smul_eq_mul, mul_one, map_mul,
      hconst_h, zero_mul] at this
    rw [hc j, this]
  let F : σ → MvPowerSeries σ O := fun k => if k = i then h else w k
  let T : σ → MvPowerSeries σ O := fun k => if k = i then c i • h else w k + c k • h
  have hT : ∀ k, HasOrderGE 2 (T k - X k) := by
    intro k
    by_cases hk : k = i
    · simp only [T, if_pos hk]
      rw [hk]
      have e : c i • h - X i = X i * (C (c i) * q - 1) := by rw [hh_def, smul_eq_C_mul]; ring
      rw [e]
      refine hasOrderGE_mul (hasOrderGE_X i) ((hasOrderGE_one_iff _).mpr ?_)
      rw [map_sub, map_mul, constantCoeff_C, map_one, ← hlam, mul_comm, hlam1, sub_self]
    · simp only [T, if_neg hk]
      have e : w k + c k • h - X k = h * (C (c k) - R k) := by
        rw [hwR k, smul_eq_C_mul]; ring
      rw [e]
      refine hasOrderGE_mul hh0 ((hasOrderGE_one_iff _).mpr ?_)
      rw [map_sub, constantCoeff_C, hR k, sub_self]
  obtain ⟨hT1, hTbij⟩ := bijective_subst_of_hasOrderGE_two_sub_X T hT
  let L : σ → MvPowerSeries σ O := fun k => if k = i then lam • X i else X k - (c k * lam) • X i
  let L' : σ → MvPowerSeries σ O := fun k => if k = i then c i • X i else X k + c k • X i
  have hL1 : ∀ k, HasOrderGE 1 (L k) := by
    intro k; simp only [L]; split_ifs
    · exact hasOrderGE_smul _ (hasOrderGE_X i)
    · exact hasOrderGE_sub (hasOrderGE_X k) (hasOrderGE_smul _ (hasOrderGE_X i))
  have hL'1 : ∀ k, HasOrderGE 1 (L' k) := by
    intro k; simp only [L']; split_ifs
    · exact hasOrderGE_smul _ (hasOrderGE_X i)
    · exact hasOrderGE_add (hasOrderGE_X k) (hasOrderGE_smul _ (hasOrderGE_X i))
  have hsL := hasSubst_of_hasOrderGE_one hL1
  have hsL' := hasSubst_of_hasOrderGE_one hL'1
  have hLL' : ∀ k, subst L' (L k) = X k := by
    intro k
    by_cases hk : k = i
    · simp only [L, if_pos hk]
      rw [subst_smul hsL', subst_X hsL']
      simp only [L', if_pos rfl]
      rw [smul_smul, hlam1, one_smul, hk]
    · simp only [L, if_neg hk]
      rw [subst_sub hsL', subst_smul hsL', subst_X hsL', subst_X hsL']
      simp only [L', if_neg hk, if_pos rfl]
      rw [smul_smul, mul_assoc, hlam1, mul_one]; abel
  have hL'L : ∀ k, subst L (L' k) = X k := by
    intro k
    by_cases hk : k = i
    · simp only [L', if_pos hk]
      rw [subst_smul hsL, subst_X hsL]
      simp only [L, if_pos rfl]
      rw [smul_smul, mul_comm, hlam1, one_smul, hk]
    · simp only [L', if_neg hk]
      rw [subst_add hsL, subst_smul hsL, subst_X hsL, subst_X hsL]
      simp only [L, if_neg hk, if_pos rfl]
      rw [smul_smul]; abel
  have hLbij := bijective_subst_of_subst_eq_X hL1 hL'1 hLL' hL'L
  have hsT := hasSubst_of_hasOrderGE_one hT1
  have hTL : ∀ k, subst T (L k) = F k := by
    intro k
    by_cases hk : k = i
    · simp only [L, F, if_pos hk]
      rw [subst_smul hsT, subst_X hsT]
      simp only [T, if_pos rfl]
      rw [smul_smul, hlam1, one_smul]
    · simp only [L, F, if_neg hk]
      rw [subst_sub hsT, subst_smul hsT, subst_X hsT, subst_X hsT]
      simp only [T, if_neg hk, if_pos rfl]
      rw [smul_smul, mul_assoc, hlam1, mul_one]; abel
  have hF1 : ∀ k, HasOrderGE 1 (F k) := fun k => by
    simp only [F]; split_ifs
    · exact hh0
    · exact (hasOrderGE_one_iff _).mpr (hw0 k)
  have hsF := hasSubst_of_hasOrderGE_one hF1
  have hFbij : Function.Bijective (fun f : MvPowerSeries σ O => subst F f) := by
    have : (fun f : MvPowerSeries σ O => subst F f) =
        (fun f : MvPowerSeries σ O => subst T f) ∘ (fun f : MvPowerSeries σ O => subst L f) := by
      funext f
      simp only [Function.comp_apply]
      rw [subst_comp_subst_apply hsL hsT, show (fun s => subst T (L s)) = F from funext hTL]
    rw [this]; exact hTbij.comp hLbij
  have hder : ∀ g, v (subst F g) = subst F (MvPowerSeries.pderiv (R := O) i g) := by
    let Φ := substAlgHom (R := O) hsF
    let E : MvPowerSeries σ O →ₗ[O] MvPowerSeries σ O :=
      (v : MvPowerSeries σ O →ₗ[O] MvPowerSeries σ O) ∘ₗ Φ.toLinearMap -
        Φ.toLinearMap ∘ₗ (MvPowerSeries.pderiv (R := O) i : MvPowerSeries σ O →ₗ[O] MvPowerSeries σ O)
    have hE : ∀ f g, E (f * g) = Φ f * E g + Φ g * E f := by
      intro f g
      simp only [E, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Derivation.coeFn_coe, map_mul, Derivation.leibniz, smul_eq_mul,
        map_add]
      ring
    have hX : ∀ k, E (X k) = 0 := by
      intro k
      simp only [E, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Derivation.coeFn_coe, Φ, substAlgHom_X]
      by_cases hk : k = i
      · simp only [F, if_pos hk]
        rw [hk, pderiv_X_self, map_one, hvh, sub_self]
      · simp only [F, if_neg hk]
        rw [pderiv_X_of_ne hk, map_zero, hw k, sub_self]
    have hΦ1 : ∀ k, HasOrderGE 1 (Φ (X k)) := fun k => by
      simp only [Φ, substAlgHom_X]; exact hF1 k
    intro g
    have := eq_zero_of_isDerivation_of_map_X_eq_zero Φ hΦ1 E hE hX g
    simp only [E, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, Derivation.coeFn_coe, Φ, substAlgHom_apply, sub_eq_zero] at this
    exact this
  let W : σ → MvPowerSeries σ O := fun k => if k = i then h ^ p else w k
  have hSubstExpandComp : ∀ g : MvPowerSeries σ O, subst W g = subst F (subst (expandSubst (R := O) p i) g) := by
    intro g
    rw [subst_comp_subst_apply (hasSubst_expandSubst (R := O) p i) hsF]
    have : W = fun s => subst F (expandSubst (R := O) p i s) := funext fun s => by
      simp only [W, expandSubst, expandWeight]
      rw [← substAlgHom_apply hsF, map_pow, substAlgHom_X]
      by_cases hs : s = i
      · simp only [F, if_pos hs]
      · simp only [F, if_neg hs, pow_one]
    rw [this]
  refine ⟨h, W, hvh, hconst_h, ?_, by simp only [W, if_pos rfl], ?_, ?_, ?_⟩
  · intro j; simp only [W]; split_ifs
    · rw [map_pow, hconst_h, zero_pow hp.out.ne_zero]
    · exact hw0 j
  · intro f; constructor
    · intro hf
      obtain ⟨g0, rfl⟩ := hFbij.2 f
      have h1 : subst F (MvPowerSeries.pderiv (R := O) i g0) = subst F (0 : MvPowerSeries σ O) := by
        rw [← hder, subst_zero_of_hasSubst hsF]; exact hf
      have h2 : MvPowerSeries.pderiv (R := O) i g0 = 0 := hFbij.1 h1
      obtain ⟨g, hg⟩ := exists_eq_subst_expandSubst_of_pderiv_eq_zero p i g0 h2
      exact ⟨g, by rw [hSubstExpandComp, ← hg]⟩
    · rintro ⟨g, rfl⟩
      rw [hSubstExpandComp, hder, pderiv_subst_expandSubst, subst_zero_of_hasSubst hsF]
  · intro g hg
    rw [hSubstExpandComp] at hg
    apply eq_zero_of_subst_expandSubst_eq_zero p i g
    apply hFbij.1
    show subst F _ = subst F (0 : MvPowerSeries σ O)
    rw [hg, subst_zero_of_hasSubst hsF]
  · intro f; exact exists_eq_sum_mul_pow_of_map_eq_one v p h hvh hnil f

end

end Desingularization.NilpotentDerivations.OrderFiltration
