import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SourceAlgebra
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : LiftedReductionData p η n n' j m}
  (hR : boundedResidueField T) (E : FieldExtensionData k P) [CompleteSpace P] [CompleteSpace E.Q]
  (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1) {s : ℕ} (b : Fin s → P)
  (hb : ∀ i, b i ∈ T.toReductionSetting.ambientAlgebra ∧ ‖b i‖ ≤ 1)
  (hspan : ∀ y ∈ T.toReductionSetting.ambientAlgebra, ∃ c : Fin s → P,
    (∀ i, MemTateAlgebra T.K' (fun l => (w l : P)) ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)

noncomputable def extensionAutomorphism : Fin m → GlobalFrames.series m E.Q := fun l => map (E.i : P →+* E.Q) (T.restriction (w l))

noncomputable def basisMap : Fin s → GlobalFrames.series m E.Q := fun i =>
  map (E.i : P →+* E.Q) (T.restriction ⟨b i, hR.2.2.2.1 _ (hb i).1⟩)

include hR hw in
lemma isIntegral_tau (l : Fin m) : IntegralityCondition (extensionAutomorphism E w l) :=
  isIntegral_map _ E.iso (isIntegral_restrict hR (hw l))

include hR hw hspan in
lemma psi_mem_adjoin (y : T.KK) (hy : (y : P) ∈ T.toReductionSetting.ambientAlgebra) (hy1 : ‖(y : P)‖ ≤ 1) :
    ∃ D : Fin s → GlobalFrames.series m P, (∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (D j) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (D j) ≤ 1) ∧
      map (E.i : P →+* E.Q) (T.restriction y) = ∑ j, GlobalFrames.comparison (extensionAutomorphism E w) (map (E.i : P →+* E.Q) (D j)) * basisMap hR E b hb j := by
  obtain ⟨c, hc, hsum⟩ := hspan y hy
  choose D hDr hDc hDe using hc
  have hcK : ∀ j, c j ∈ T.KK := fun j => hDe j ▸ evalAt_mem w hw (hDr j) (fun I => (hDc j I).1)
  have hyK : y = ∑ j, (⟨c j, hcK j⟩ : T.KK) * ⟨b j, hR.2.2.2.1 _ (hb j).1⟩ := by
    apply Subtype.ext; simp [hsum]
  have hres : ∀ j, T.restriction ⟨c j, hcK j⟩ = GlobalFrames.comparison (fun l => T.restriction (w l)) (D j) := fun j => by
    have : (⟨c j, hcK j⟩ : T.KK) = ⟨_, evalAt_mem w hw (hDr j) (fun I => (hDc j I).1)⟩ :=
      Subtype.ext (hDe j).symm
    rw [this, restrict_evalAt hR w hw (hDr j) (fun I => (hDc j I).1)]
  refine ⟨D, fun j => ⟨hDr j, supNorm_le zero_le_one fun I => (hDc j I).2.trans hy1⟩, ?_⟩
  rw [hyK, ← restrictHom_apply hR, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, restrictHom_apply, restrictHom_apply, hres j, map_mul (map (E.i : P →+* E.Q)),
    map_comp (E.i : P →+* E.Q) (fun x => E.iso x) (fun l => isIntegral_restrict hR (hw l)) (hDr j)]
  rfl

include hR hw hspan in
lemma psi_aeval {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (hA : ∀ a l, A a l ∈ T.K')
    (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) (c : MvPolynomial (Fin M) P) (hc : ∀ α, ‖c.coeff α‖ ≤ 1) :
    ∃ Ec : Fin s → GlobalFrames.series m E.Q, (∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (Ec j) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Ec j) ≤ 1) ∧
      map (E.i : P →+* E.Q) (MvPolynomial.aeval (T.coordinate h A) c) =
        ∑ j, GlobalFrames.comparison (extensionAutomorphism E w) (Ec j) * basisMap hR E b hb j := by
  classical
  choose D hD hDeq using fun α => psi_mem_adjoin hR E w hw b hb hspan (variablePow h A hA α)
    (subalgebra_le_adjoin (variablePow_mem_sourceAlgebra h A hA α)) (norm_variablePow_le_one h A hA hx α)
  have hτ := isIntegral_tau hR E w hw
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  have hDr : ∀ α j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (map (E.i : P →+* E.Q) (D α j)) := fun α j => isRestricted_map _ hiso (hD α j).1
  have hae : MvPolynomial.aeval (T.coordinate h A) c =
      ∑ α ∈ c.support, C (c.coeff α) * T.restriction (variablePow h A hA α) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [prod_pow_roots h A hR hA α]; rfl
  refine ⟨fun j => ∑ α ∈ c.support, E.i (c.coeff α) • map (E.i : P →+* E.Q) (D α j), fun j =>
    ⟨isRestricted_sum _ _ fun α _ => isRestricted_smul _ (hDr α j),
     supNorm_sum_le _ _ zero_le_one (fun α _ => restricted_bound (isRestricted_smul _ (hDr α j))) fun α _ => ?_⟩, ?_⟩
  · rw [supNorm_smul _ (restricted_bound (hDr α j)), supNorm_map _ hiso, E.iso]
    nlinarith [hc α, (hD α j).2, norm_nonneg (c.coeff α), supNorm_nonneg (D α j)]
  · rw [hae, map_sum]
    have h1 : ∀ α, map (E.i : P →+* E.Q) (C (c.coeff α) * T.restriction (variablePow h A hA α)) =
        E.i (c.coeff α) • ∑ j, GlobalFrames.comparison (extensionAutomorphism E w) (map (E.i : P →+* E.Q) (D α j)) * basisMap hR E b hb j := by
      intro α; rw [map_mul, map_C, hDeq α, smul_eq_C_mul]; rfl
    have h2 : ∀ j, GlobalFrames.comparison (extensionAutomorphism E w) (∑ α ∈ c.support, E.i (c.coeff α) • map (E.i : P →+* E.Q) (D α j)) =
        ∑ α ∈ c.support, E.i (c.coeff α) • GlobalFrames.comparison (extensionAutomorphism E w) (map (E.i : P →+* E.Q) (D α j)) := by
      intro j
      rw [comp_sum hτ _ _ fun α _ => isRestricted_smul _ (hDr α j)]
      exact Finset.sum_congr rfl fun α _ => comp_smul _ _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α]
    simp_rw [h2, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
    rw [Finset.sum_comm]

omit [CompleteSpace P] [CompleteSpace E.Q] in
lemma isRestricted_aeval {M : ℕ} {σ : Fin M → GlobalFrames.series m P} (hσ : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (σ a))
    (c : MvPolynomial (Fin M) P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPolynomial.aeval σ c) := by
  induction c using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact (Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.restrict (Fin m) P).algebraMap_mem a
  | add f g hf hg => rw [map_add]; exact isRestricted_add hf hg
  | mul_X f a hf => rw [map_mul, MvPolynomial.aeval_X]; exact isRestricted_mul hf (hσ a)

noncomputable def extensionBound {s₄ : ℕ} (β : Fin s₄ → MvPolynomial (Fin m) P) : Fin s₄ × Fin s → GlobalFrames.series m E.Q :=
  fun u => basisMap hR E b hb u.2 * map (E.i : P →+* E.Q) (β u.1 : GlobalFrames.series m P)

include hR hw hspan in
lemma exists_approx_representative {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (hA : ∀ a l, A a l ∈ T.K')
    (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) {s₄ : ℕ} (β : Fin s₄ → MvPolynomial (Fin m) P)
    (hIntegralPolyApprox : ∀ G : MvPolynomial (Fin m) P, (∀ I, ‖G.coeff I‖ ≤ 1) →
      ∃ c : Fin s₄ → MvPolynomial (Fin M) P, (∀ i I, ‖(c i).coeff I‖ ≤ 1) ∧
        Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((G : GlobalFrames.series m P) - ∑ i, MvPolynomial.aeval (T.coordinate h A) (c i) * (β i : GlobalFrames.series m P)) < 1)
    {g : GlobalFrames.series m P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hg1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g ≤ 1) :
    ∃ θ, θ < 1 ∧ representative (extensionAutomorphism E w) (extensionBound hR E b hb β) θ (map (E.i : P →+* E.Q) g) := by
  classical
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨pp, hp1, hp2⟩ := exists_polynomial_approx hg (by norm_num : (0 : ℝ) < 1 / 2)
  have hppc : ∀ I, ‖pp.coeff I‖ ≤ 1 := fun I => by
    have := hp2 I; rw [MvPolynomial.coeff_coe] at this
    exact this.trans ((norm_coeff_le_supNorm (restricted_bound hg) I).trans hg1)
  obtain ⟨c, hc, herr⟩ := hIntegralPolyApprox pp hppc
  choose Ec hEc hEceq using fun k => psi_aeval hR E w hw b hb hspan h A hA hx (c k) (hc k)
  set errF := (pp : GlobalFrames.series m P) - ∑ i, MvPolynomial.aeval (T.coordinate h A) (c i) * (β i : GlobalFrames.series m P)
  have hxrR : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.coordinate h A a) := fun a =>
    isRestricted_sum _ _ fun l _ => isRestricted_smul _ (T.H.restr _)
  have herrR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted errF := isRestricted_sub (isRestricted_coe pp) (isRestricted_sum _ _ fun i _ =>
    isRestricted_mul (isRestricted_aeval hxrR _) (isRestricted_coe _))
  refine ⟨max (1 / 2) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm errF), max_lt (by norm_num) herr, fun u => Ec u.1 u.2,
    fun u => hEc u.1 u.2, ?_⟩
  have key : map (E.i : P →+* E.Q) g - ∑ u, GlobalFrames.comparison (extensionAutomorphism E w) (Ec u.1 u.2) * extensionBound hR E b hb β u =
      map (E.i : P →+* E.Q) (g - (pp : GlobalFrames.series m P)) + map (E.i : P →+* E.Q) errF := by
    have hs : ∑ u, GlobalFrames.comparison (extensionAutomorphism E w) (Ec u.1 u.2) * extensionBound hR E b hb β u =
        map (E.i : P →+* E.Q) (∑ i, MvPolynomial.aeval (T.coordinate h A) (c i) * (β i : GlobalFrames.series m P)) := by
      rw [Fintype.sum_prod_type, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hEceq k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [extensionBound]; ring
    rw [hs]; simp only [errF, map_sub]; ring
  rw [key]
  refine (supNorm_add_le (hasBoundedCoeffs_map _ hiso (restricted_bound (isRestricted_sub hg (isRestricted_coe pp))))
    (hasBoundedCoeffs_map _ hiso (restricted_bound herrR))).trans (max_le_max ?_ ?_)
  · rw [supNorm_map _ hiso]; exact supNorm_le (by norm_num) fun I => (hp1 I).le
  · rw [supNorm_map _ hiso]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField
