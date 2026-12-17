import Desingularization.SemistableReduction.PthRootSeries.NilpotentDerivationExpansion
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

noncomputable def frobeniusSubst {σ : Type} [DecidableEq σ] {R : Type*} [CommRing R] (p : ℕ) (m₀ : σ) :
    σ → MvPowerSeries σ R := fun m => if m = m₀ then X m ^ p else X m

section
variable {σ : Type} [DecidableEq σ] {R : Type*} [CommRing R]

lemma frobeniusSubst_pow (p : ℕ) (m₀ s : σ) (e : ℕ) :
    (frobeniusSubst (R := R) p m₀ s) ^ e = monomial (Finsupp.single s ((if s = m₀ then p else 1) * e)) 1 := by
  unfold frobeniusSubst
  split_ifs with h
  · rw [← pow_mul, X_pow_eq]
  · rw [X_pow_eq, one_mul]

lemma constantCoeff_frobeniusSubst (p : ℕ) (hp : 0 < p) (m₀ m : σ) : constantCoeff (frobeniusSubst (R := R) p m₀ m) = 0 := by
  unfold frobeniusSubst
  split_ifs
  · rw [map_pow, constantCoeff_X, zero_pow hp.ne']
  · exact constantCoeff_X m

lemma hasSubst_frobeniusSubst [Finite σ] (p : ℕ) (hp : 0 < p) (m₀ : σ) : HasSubst (frobeniusSubst (R := R) p m₀) :=
  hasSubst_of_constantCoeff_zero fun m => constantCoeff_frobeniusSubst p hp m₀ m

lemma sum_single_ite_mul_eq_update (p : ℕ) (m₀ : σ) (d : σ →₀ ℕ) :
    (∑ s ∈ d.support, Finsupp.single s ((if s = m₀ then p else 1) * d s)) =
      Finsupp.update d m₀ (p * d m₀) := by
  ext t
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  rw [Finsupp.update_apply]
  by_cases ht : t = m₀
  · subst ht
    split_ifs with h1 <;> simp_all
  · split_ifs with h1 <;> simp_all

lemma prod_frobeniusSubst_pow (p : ℕ) (m₀ : σ) (d : σ →₀ ℕ) :
    (d.prod fun s e => (frobeniusSubst (R := R) p m₀ s) ^ e) = monomial (Finsupp.update d m₀ (p * d m₀)) 1 := by
  unfold Finsupp.prod
  simp only [frobeniusSubst_pow]
  rw [prod_monomial, sum_single_ite_mul_eq_update, Finset.prod_const_one]

end

theorem coeff_subst_frobeniusSubst {σ : Type} [Finite σ] [DecidableEq σ] {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p)
    (m₀ : σ) (g : MvPowerSeries σ R) (L : σ →₀ ℕ) : coeff L (subst (frobeniusSubst p m₀) g) =
      if p ∣ L m₀ then coeff (Finsupp.update L m₀ (L m₀ / p)) g else 0 := by
  rw [coeff_subst (hasSubst_frobeniusSubst p hp m₀)]
  simp only [prod_frobeniusSubst_pow, coeff_monomial]
  split_ifs with hd
  · rw [finsum_eq_single _ (Finsupp.update L m₀ (L m₀ / p))]
    · rw [if_pos, smul_eq_mul, mul_one]
      ext t
      rw [Finsupp.update_apply, Finsupp.update_apply]
      by_cases ht : t = m₀
      · subst ht; simp [Nat.mul_div_cancel' hd]
      · simp [ht]
    · intro d hne
      rw [if_neg, smul_zero]
      intro hL
      apply hne
      have hm : L m₀ = p * d m₀ := by rw [hL]; simp
      ext t
      rw [Finsupp.update_apply]
      by_cases ht : t = m₀
      · subst ht; simp [hm, Nat.mul_div_cancel_left _ hp]
      · simp only [ht, if_false]; rw [hL]; simp [ht]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg, smul_zero]
    intro hL
    apply hd
    rw [hL]; simp

noncomputable def frobeniusComponent {σ : Type} [DecidableEq σ] {R : Type*} [CommRing R] (p : ℕ) (m₀ : σ) (a : ℕ)
    (G : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun K => coeff (Finsupp.update K m₀ (p * K m₀ + a)) G

lemma coeff_frobeniusComponent {σ : Type} [DecidableEq σ] {R : Type*} [CommRing R] (p : ℕ) (m₀ : σ) (a : ℕ)
    (G : MvPowerSeries σ R) (K : σ →₀ ℕ) :
    coeff K (frobeniusComponent p m₀ a G) = coeff (Finsupp.update K m₀ (p * K m₀ + a)) G := by
  rw [coeff_apply]; rfl

theorem exists_eq_sum_subst_frobeniusSubst_mul_X_pow {σ : Type} [Finite σ] [DecidableEq σ] {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p)
    (m₀ : σ) (G : MvPowerSeries σ R) :
    ∃ Gs : Fin p → MvPowerSeries σ R, G = ∑ a, subst (frobeniusSubst p m₀) (Gs a) * X m₀ ^ (a : ℕ) := by
  refine ⟨fun a => frobeniusComponent p m₀ a G, ?_⟩
  ext L
  rw [map_sum]
  simp only [X_pow_eq, coeff_mul_monomial, mul_one, Finsupp.single_le_iff, coeff_subst_frobeniusSubst p hp,
    coeff_frobeniusComponent]
  have hr : L m₀ % p < p := Nat.mod_lt _ hp
  rw [Finset.sum_eq_single (⟨L m₀ % p, hr⟩ : Fin p)]
  · simp only
    have hle : L m₀ % p ≤ L m₀ := Nat.mod_le _ _
    have hsub : (L - Finsupp.single m₀ (L m₀ % p)) m₀ = L m₀ - L m₀ % p := by simp
    rw [if_pos hle, hsub, if_pos (Nat.dvd_sub_mod _)]
    refine congrArg (fun K => coeff K G) ?_
    ext t
    simp only [Finsupp.update_apply]
    by_cases ht : t = m₀
    · subst ht
      simp only [if_true]
      have := Nat.div_mul_cancel (Nat.dvd_sub_mod (n := p) (L t))
      rw [Nat.mul_comm] at this
      omega
    · simp [ht, Finsupp.single_apply, Ne.symm ht]
  · intro a _ hne
    by_cases h1 : (a : ℕ) ≤ L m₀
    · rw [if_pos h1]
      have hsub : (L - Finsupp.single m₀ (a : ℕ)) m₀ = L m₀ - a := by simp
      rw [hsub]
      by_cases h2 : p ∣ L m₀ - a
      · exfalso
        apply hne
        obtain ⟨c, hc⟩ := h2
        have hL : L m₀ = a + p * c := by omega
        ext
        simp only
        rw [hL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
      · rw [if_neg h2]
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isCoeffwiseInjectiveSubst_frobeniusSubst {j : ℕ} {P : Type u} [NormedField P] (p : ℕ) (hp : 0 < p) (m₀ : Fin j) :
    Desingularization.SemistableReduction.ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst (frobeniusSubst (R := P) p m₀) := by
  refine ⟨fun m => ⟨fun I => ?_, constantCoeff_frobeniusSubst p hp m₀ m⟩, fun g _ I => ?_⟩
  · rw [← pow_one (frobeniusSubst p m₀ m), frobeniusSubst_pow, coeff_monomial]
    split_ifs <;> simp
  · refine ⟨Finsupp.update I m₀ (p * I m₀), le_of_eq ?_⟩
    rw [coeff_subst_frobeniusSubst p hp]
    simp [Nat.mul_div_cancel_left _ hp]

lemma constantCoeff_subst_eq_constantCoeff {σ : Type} [Finite σ] {R : Type*} [CommRing R]
    (a : σ → MvPowerSeries σ R) (ha0 : ∀ m, constantCoeff (a m) = 0) (F : MvPowerSeries σ R) :
    constantCoeff (subst a F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero ha0
  have h1 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  have h2 := constantCoeff_subst_eq_zero ha ha0 h1
  rw [subst_sub ha, map_sub, subst_C, constantCoeff_C, sub_eq_zero] at h2
  exact h2

lemma charP_mvPowerSeries {σ : Type} {O : Type*} [CommRing O] (p : ℕ) [CharP O p] :
    CharP (MvPowerSeries σ O) p :=
  charP_of_injective_algebraMap (R := O) (A := MvPowerSeries σ O) (fun x y hxy => by
    have := congrArg (constantCoeff (σ := σ) (R := O)) hxy
    rwa [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, smul_eq_C_mul,
      mul_one, mul_one, constantCoeff_C, constantCoeff_C] at this) p

theorem subst_update_bijective_of_derivation_eq_one {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [CharP O p] {σ : Type} [Fintype σ]
    [DecidableEq σ] (v : Derivation O (MvPowerSeries σ O) (MvPowerSeries σ O)) (m₀ : σ)
    (h : MvPowerSeries σ O) (w : σ → MvPowerSeries σ O) (hvh : v h = 1) (hh0 : constantCoeff h = 0)
    (hw0 : ∀ m, constantCoeff (w m) = 0) (hwm : w m₀ = h ^ p)
    (hker : ∀ f, v f = 0 ↔ ∃ g : MvPowerSeries σ O, f = subst w g)
    (hinj : ∀ g : MvPowerSeries σ O, subst w g = (0 : MvPowerSeries σ O) → g = 0)
    (hdec : ∀ f, ∃ c : Fin p → MvPowerSeries σ O, (∀ a, v (c a) = 0) ∧ f = ∑ a, c a * h ^ (a : ℕ)) :
    (∀ G, ∃ F : MvPowerSeries σ O, subst (Function.update w m₀ h) F = G) ∧
    (∀ F : MvPowerSeries σ O, subst (Function.update w m₀ h) F = 0 → F = 0) ∧
    (∀ g : MvPowerSeries σ O, subst (Function.update w m₀ h) (subst (frobeniusSubst (R := O) p m₀) g) = subst w g) ∧
    ∃ Λ : σ → MvPowerSeries σ O, (∀ m, constantCoeff (Λ m) = 0) ∧
      ∀ m, subst Λ (Function.update w m₀ h m) = X m := by
  have : CharP (MvPowerSeries σ O) p := charP_mvPowerSeries p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he0 : ∀ m, constantCoeff (Function.update w m₀ h m) = 0 := by
    intro m
    by_cases hm : m = m₀
    · rw [hm, Function.update_self, hh0]
    · rw [Function.update_of_ne hm, hw0]
  have he : HasSubst (Function.update w m₀ h) := hasSubst_of_constantCoeff_zero he0
  have hF : HasSubst (frobeniusSubst (R := O) p m₀) := hasSubst_frobeniusSubst p hp m₀
  have hc : ∀ g : MvPowerSeries σ O, subst (Function.update w m₀ h) (subst (frobeniusSubst (R := O) p m₀) g) = subst w g := by
    intro g
    rw [subst_comp_subst_apply hF he]
    congr 1
    funext s
    unfold frobeniusSubst
    by_cases hs : s = m₀
    · rw [if_pos hs, subst_pow he, subst_X he, hs, Function.update_self, hwm]
    · rw [if_neg hs, subst_X he, Function.update_of_ne hs]
  have hsum : ∀ Gs : Fin p → MvPowerSeries σ O,
      subst (Function.update w m₀ h) (∑ a, subst (frobeniusSubst (R := O) p m₀) (Gs a) * X m₀ ^ (a : ℕ)) =
        ∑ a, subst w (Gs a) * h ^ (a : ℕ) := by
    intro Gs
    rw [← coe_substAlgHom he, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_pow, coe_substAlgHom he, hc, subst_X he, Function.update_self]
  have hsurj : ∀ G, ∃ F : MvPowerSeries σ O, subst (Function.update w m₀ h) F = G := by
    intro G
    obtain ⟨c, hcv, hG⟩ := hdec G
    choose g hg using fun a => (hker (c a)).1 (hcv a)
    refine ⟨∑ a, subst (frobeniusSubst p m₀) (g a) * X m₀ ^ (a : ℕ), ?_⟩
    rw [hsum, hG]
    exact Finset.sum_congr rfl fun a _ => by rw [hg a]
  have hinje : ∀ F : MvPowerSeries σ O, subst (Function.update w m₀ h) F = 0 → F = 0 := by
    intro F hF0
    obtain ⟨Gs, hGs⟩ := exists_eq_sum_subst_frobeniusSubst_mul_X_pow p hp m₀ F
    rw [hGs, hsum] at hF0
    have h2 := eq_zero_of_sum_mul_pow_eq_zero (⊤ : Subring (MvPowerSeries σ O)) v.toLinearMap.toAddMonoidHom
      (fun x _ => Subring.mem_top _)
      (fun x _ y _ => by
        show v (x * y) = v x * y + x * v y
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring)
      h (Subring.mem_top _) (by simpa using hvh) (fun a => subst w (Gs a))
      (fun a => ⟨Subring.mem_top _, by simpa using (hker _).2 ⟨Gs a, rfl⟩⟩) hF0
    have h3 : ∀ a, Gs a = 0 := fun a => hinj _ (congrFun h2 a)
    rw [hGs]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [h3 a, ← coe_substAlgHom hF, map_zero, zero_mul]
  refine ⟨hsurj, hinje, hc, ?_⟩
  choose Λ hΛ using fun m => hsurj (X m)
  have hΛ0 : ∀ m, constantCoeff (Λ m) = 0 := by
    intro m
    have := congrArg (constantCoeff (σ := σ) (R := O)) (hΛ m)
    rwa [constantCoeff_subst_eq_constantCoeff _ he0, constantCoeff_X] at this
  have hΛs : HasSubst Λ := hasSubst_of_constantCoeff_zero hΛ0
  refine ⟨Λ, hΛ0, fun m => ?_⟩
  have key : subst (Function.update w m₀ h) (subst Λ (Function.update w m₀ h m)) =
      subst (Function.update w m₀ h) (X m : MvPowerSeries σ O) := by
    rw [subst_comp_subst_apply hΛs he, show (fun s => subst (Function.update w m₀ h) (Λ s)) =
      (X : σ → MvPowerSeries σ O) from funext hΛ, subst_self, subst_X he]
    rfl
  have := hinje (subst Λ (Function.update w m₀ h m) - X m) (by rw [subst_sub he, key, sub_self])
  exact sub_eq_zero.mp this

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
