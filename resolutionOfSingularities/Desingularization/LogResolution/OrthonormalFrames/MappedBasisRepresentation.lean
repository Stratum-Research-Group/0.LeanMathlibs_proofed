import Desingularization.LogResolution.OrthonormalFrames.CoordinateMonomials
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}
  (hR : HasRestrictTaylorProperties T) (E : BigIsometricExtension k P) [CompleteSpace P] [CompleteSpace E.Q]
  (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1) {s : ℕ} (b : Fin s → P)
  (hb : ∀ i, b i ∈ T.toUltrametricSetting.adjoinRangeClosure ∧ ‖b i‖ ≤ 1)
  (hspan : ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, ∃ c : Fin s → P,
    (∀ i, MemTateAlgebra T.K' (fun l => (w l : P)) ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)

noncomputable def mappedCoords : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q := fun l => map (E.i : P →+* E.Q) (T.restrictTaylor (w l))

noncomputable def mappedBasis : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q := fun i =>
  map (E.i : P →+* E.Q) (T.restrictTaylor ⟨b i, hR.2.2.2.1 _ (hb i).1⟩)

include hR hw in
lemma coeffNormLeOne_mappedCoords (l : Fin m) : CoeffNormLeOne (mappedCoords E w l) :=
  coeffNormLeOne_map _ E.iso (coeffNormLeOne_restrictTaylor hR (hw l))

include hR hw hspan in
lemma exists_map_restrictTaylor_eq_sum_comp_mappedBasis (y : T.KK) (hy : (y : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) (hy1 : ‖(y : P)‖ ≤ 1) :
    ∃ D : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (D j) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (D j) ≤ 1) ∧
      map (E.i : P →+* E.Q) (T.restrictTaylor y) = ∑ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (map (E.i : P →+* E.Q) (D j)) * mappedBasis hR E b hb j := by
  obtain ⟨c, hc, hsum⟩ := hspan y hy
  choose D hDr hDc hDe using hc
  have hcK : ∀ j, c j ∈ T.KK := fun j => hDe j ▸ evalTsum_mem_ambientField w hw (hDr j) (fun I => (hDc j I).1)
  have hyK : y = ∑ j, (⟨c j, hcK j⟩ : T.KK) * ⟨b j, hR.2.2.2.1 _ (hb j).1⟩ := by
    apply Subtype.ext; simp [hsum]
  have hres : ∀ j, T.restrictTaylor ⟨c j, hcK j⟩ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => T.restrictTaylor (w l)) (D j) := fun j => by
    have : (⟨c j, hcK j⟩ : T.KK) = ⟨_, evalTsum_mem_ambientField w hw (hDr j) (fun I => (hDc j I).1)⟩ :=
      Subtype.ext (hDe j).symm
    rw [this, restrictTaylor_evalTsum hR w hw (hDr j) (fun I => (hDc j I).1)]
  refine ⟨D, fun j => ⟨hDr j, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => (hDc j I).2.trans hy1⟩, ?_⟩
  rw [hyK, ← restrictTaylorHom_apply hR, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, restrictTaylorHom_apply, restrictTaylorHom_apply, hres j, map_mul (map (E.i : P →+* E.Q)),
    map_comp (E.i : P →+* E.Q) (fun x => E.iso x) (fun l => coeffNormLeOne_restrictTaylor hR (hw l)) (hDr j)]
  rfl

include hR hw hspan in
lemma exists_map_aeval_eq_sum_comp_mappedBasis {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (hA : ∀ a l, A a l ∈ T.K')
    (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) (c : MvPolynomial (Fin M) P) (hc : ∀ α, ‖c.coeff α‖ ≤ 1) :
    ∃ Ec : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q, (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (Ec j) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Ec j) ≤ 1) ∧
      map (E.i : P →+* E.Q) (MvPolynomial.aeval (T.hullRestriction h A) c) =
        ∑ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (Ec j) * mappedBasis hR E b hb j := by
  classical
  choose D hD hDeq using fun α => exists_map_restrictTaylor_eq_sum_comp_mappedBasis hR E w hw b hb hspan (coordMonomial h A hA α)
    (mem_adjoinRangeClosure_of_mem_subringClosureCoeffRange (coordMonomial_mem_subringClosureCoeffRange h A hA α)) (norm_coordMonomial_le_one h A hA hx α)
  have hτ := coeffNormLeOne_mappedCoords hR E w hw
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  have hDr : ∀ α j, Desingularization.NonarchimedeanAnalysis.IsRestricted (map (E.i : P →+* E.Q) (D α j)) := fun α j => isRestricted_map _ hiso (hD α j).1
  have hae : MvPolynomial.aeval (T.hullRestriction h A) c =
      ∑ α ∈ c.support, C (c.coeff α) * T.restrictTaylor (coordMonomial h A hA α) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [prod_hullRestriction_pow h A hR hA α]; rfl
  refine ⟨fun j => ∑ α ∈ c.support, E.i (c.coeff α) • map (E.i : P →+* E.Q) (D α j), fun j =>
    ⟨isRestricted_sum _ _ fun α _ => isRestricted_smul _ (hDr α j),
     supNorm_sum_le _ _ zero_le_one (fun α _ => hasBoundedCoeffs_of_isRestricted (isRestricted_smul _ (hDr α j))) fun α _ => ?_⟩, ?_⟩
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (hDr α j)), supNorm_map _ hiso, E.iso]
    nlinarith [hc α, (hD α j).2, norm_nonneg (c.coeff α), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (D α j)]
  · rw [hae, map_sum]
    have h1 : ∀ α, map (E.i : P →+* E.Q) (C (c.coeff α) * T.restrictTaylor (coordMonomial h A hA α)) =
        E.i (c.coeff α) • ∑ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (map (E.i : P →+* E.Q) (D α j)) * mappedBasis hR E b hb j := by
      intro α; rw [map_mul, map_C, hDeq α, smul_eq_C_mul]; rfl
    have h2 : ∀ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (∑ α ∈ c.support, E.i (c.coeff α) • map (E.i : P →+* E.Q) (D α j)) =
        ∑ α ∈ c.support, E.i (c.coeff α) • Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (map (E.i : P →+* E.Q) (D α j)) := by
      intro j
      rw [comp_sum hτ _ _ fun α _ => isRestricted_smul _ (hDr α j)]
      exact Finset.sum_congr rfl fun α _ => comp_smul _ _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α]
    simp_rw [h2, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
    rw [Finset.sum_comm]

omit [CompleteSpace P] [CompleteSpace E.Q] in
lemma isRestricted_aeval {M : ℕ} {σ : Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.IsRestricted (σ a))
    (c : MvPolynomial (Fin M) P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval σ c) := by
  induction c using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact (tateAlgebra (Fin m) P).algebraMap_mem a
  | add f g hf hg => rw [map_add]; exact isRestricted_add hf hg
  | mul_X f a hf => rw [map_mul, MvPolynomial.aeval_X]; exact isRestricted_mul hf (hσ a)

noncomputable def basisProducts {s₄ : ℕ} (β : Fin s₄ → MvPolynomial (Fin m) P) : Fin s₄ × Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q :=
  fun u => mappedBasis hR E b hb u.2 * map (E.i : P →+* E.Q) (β u.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)

include hR hw hspan in
lemma exists_isApproxRepresented_map {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (hA : ∀ a l, A a l ∈ T.K')
    (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) {s₄ : ℕ} (β : Fin s₄ → MvPolynomial (Fin m) P)
    (hIntegralPolyApprox : ∀ G : MvPolynomial (Fin m) P, (∀ I, ‖G.coeff I‖ ≤ 1) →
      ∃ c : Fin s₄ → MvPolynomial (Fin M) P, (∀ i I, ‖(c i).coeff I‖ ≤ 1) ∧
        Desingularization.NonarchimedeanAnalysis.supNorm ((G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) - ∑ i, MvPolynomial.aeval (T.hullRestriction h A) (c i) * (β i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) < 1)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hg1 : Desingularization.NonarchimedeanAnalysis.supNorm g ≤ 1) :
    ∃ θ, θ < 1 ∧ IsApproxRepresented (mappedCoords E w) (basisProducts hR E b hb β) θ (map (E.i : P →+* E.Q) g) := by
  classical
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨pp, hp1, hp2⟩ := exists_mvPolynomial_norm_coeff_sub_lt hg (by norm_num : (0 : ℝ) < 1 / 2)
  have hppc : ∀ I, ‖pp.coeff I‖ ≤ 1 := fun I => by
    have := hp2 I; rw [MvPolynomial.coeff_coe] at this
    exact this.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hg) I).trans hg1)
  obtain ⟨c, hc, herr⟩ := hIntegralPolyApprox pp hppc
  choose Ec hEc hEceq using fun k => exists_map_aeval_eq_sum_comp_mappedBasis hR E w hw b hb hspan h A hA hx (c k) (hc k)
  set errF := (pp : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) - ∑ i, MvPolynomial.aeval (T.hullRestriction h A) (c i) * (β i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  have hxrR : ∀ a, Desingularization.NonarchimedeanAnalysis.IsRestricted (T.hullRestriction h A a) := fun a =>
    isRestricted_sum _ _ fun l _ => isRestricted_smul _ (T.H.restr _)
  have herrR : Desingularization.NonarchimedeanAnalysis.IsRestricted errF := isRestricted_sub (isRestricted_coe pp) (isRestricted_sum _ _ fun i _ =>
    isRestricted_mul (isRestricted_aeval hxrR _) (isRestricted_coe _))
  refine ⟨max (1 / 2) (Desingularization.NonarchimedeanAnalysis.supNorm errF), max_lt (by norm_num) herr, fun u => Ec u.1 u.2,
    fun u => hEc u.1 u.2, ?_⟩
  have key : map (E.i : P →+* E.Q) g - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (Ec u.1 u.2) * basisProducts hR E b hb β u =
      map (E.i : P →+* E.Q) (g - (pp : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) + map (E.i : P →+* E.Q) errF := by
    have hs : ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (Ec u.1 u.2) * basisProducts hR E b hb β u =
        map (E.i : P →+* E.Q) (∑ i, MvPolynomial.aeval (T.hullRestriction h A) (c i) * (β i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) := by
      rw [Fintype.sum_prod_type, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hEceq k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [basisProducts]; ring
    rw [hs]; simp only [errF, map_sub]; ring
  rw [key]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_map _ hiso (hasBoundedCoeffs_of_isRestricted (isRestricted_sub hg (isRestricted_coe pp))))
    (hasBoundedCoeffs_map _ hiso (hasBoundedCoeffs_of_isRestricted herrR))).trans (max_le_max ?_ ?_)
  · rw [supNorm_map _ hiso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by norm_num) fun I => (hp1 I).le
  · rw [supNorm_map _ hiso]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation
