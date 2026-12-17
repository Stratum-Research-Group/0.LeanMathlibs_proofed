import Foliation.AllRanks.Resolution.ContactSystemStages

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.StageStability

open Resolution

variable {M : Type*} [CommRing M]

section Y

variable (Δ : DerivationDatum M) {q : Ideal M} (hq : q.IsPrime) (xs : List M) (u : M)
  (Yf : Fin xs.length → Fin Δ.rank → M)

lemma unit_smul_sub_sum_mem_g (hYf : ∀ l i, Δ.action (Yf l) (xs.get i) = if l = i then u else 0)
    (ζ : Fin Δ.rank → M) : u • ζ - ∑ l, Δ.action ζ (xs.get l) • Yf l ∈ Δ.fieldsVanishingOn xs := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  rw [act_sub_vec, act_smul_vec, act_sum_vec]
  simp only [act_smul_vec, hYf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma dual_derivation_mem_g_drop (hYf : ∀ l i, Δ.action (Yf l) (xs.get i) = if l = i then u else 0) (l : Fin xs.length) :
    Yf l ∈ Δ.fieldsVanishingOn (xs.drop (l.1 + 1)) := by
  intro x hx
  obtain ⟨s, hls, rfl⟩ := exists_get_of_mem_drop_succ xs l.1 x hx
  rw [hYf, if_neg]
  intro h; rw [h] at hls; exact lt_irrefl _ hls

lemma hasDegreeAt_dual_derivation (hanch : ∀ a b f, Δ.action (Δ.bracket a b) f = Δ.action a (Δ.action b f) - Δ.action b (Δ.action a f))
    (hu : u ∉ q) (hYf : ∀ l i, Δ.action (Yf l) (xs.get i) = if l = i then u else 0)
    (S : Set (M × ℚ)) (ι : ℚ) (hι : 0 ≤ ι) (t : Fin xs.length) (d : ℚ) (hd : 0 ≤ d)
    (h0 : ∀ e, ∀ y ∈ reesOfGens S e,
      Δ.action (Yf t) y ∈ saturation q hq (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) S ι) (e - d))) :
    ∀ e, ∀ y ∈ reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) S ι) e,
      Δ.action (Yf t) y ∈ saturation q hq (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) S ι) (e - d)) := by
  set Ca := reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) S ι) with hCa
  have hanti : ∀ {e e'}, e ≤ e' → saturation q hq (Ca e') ≤ saturation q hq (Ca e) :=
    fun h => saturation_mono hq (StageStability.rees_antitone _ h)

  have W : ∀ g b, (g, b) ∈ S → ∀ m : ℕ, ∀ z ∈ Δ.iteratedActions (Δ.fieldsVanishingOn xs) g m,
      Δ.action (Yf t) z ∈ saturation q hq (Ca (b - d - m * ι)) := by
    intro g b hgb m
    induction m with
    | zero =>
      intro z hz
      have hzg : z = g := hz
      rw [hzg]
      simpa using h0 b g (mem_rees_of_mem_gens (p := (g, b)) hgb)
    | succ m ih =>
      rintro _ ⟨θ, hθ, z0, hz0, rfl⟩
      set Y := Yf t
      set ζ := Δ.bracket Y θ
      have hθ' := unit_smul_sub_sum_mem_g Δ xs u Yf hYf ζ
      set θ'' := u • ζ - ∑ l, Δ.action ζ (xs.get l) • Yf l
      have hθx : ∀ l, Δ.action θ (xs.get l) = 0 := fun l => hθ _ (List.get_mem xs l)
      have hsum : ∑ l, Δ.action ζ (xs.get l) * Δ.action (Yf l) z0 = -(Δ.action θ u * Δ.action Y z0) := by
        rw [Finset.sum_eq_single t]
        · rw [hanch, hθx, act_zero, hYf, if_pos rfl]; ring
        · intro l _ hl
          rw [hanch, hθx, act_zero, hYf, if_neg (Ne.symm hl), act_zero]; ring
        · intro h; exact absurd (Finset.mem_univ t) h
      have hθ''z : Δ.action θ'' z0 = u * Δ.action ζ z0 - ∑ l, Δ.action ζ (xs.get l) * Δ.action (Yf l) z0 := by
        rw [act_sub_vec, act_smul_vec, act_sum_vec]
        simp only [act_smul_vec]
      have hcomm : Δ.action Y (Δ.action θ z0) = Δ.action θ (Δ.action Y z0) + Δ.action ζ z0 := by
        rw [hanch]; ring
      have key : u * Δ.action Y (Δ.action θ z0) =
          u * Δ.action θ (Δ.action Y z0) + Δ.action θ'' z0 - Δ.action θ u * Δ.action Y z0 := by
        rw [hθ''z, hsum, hcomm]; ring
      have hm : ((m + 1 : ℕ) : ℚ) * ι = m * ι + ι := by push_cast; ring
      apply mem_saturation_of_mul hq hu
      rw [key]
      refine sub_mem (add_mem ?_ ?_) ?_
      · refine Ideal.mul_mem_left _ _ ?_
        have := act_mem_saturation hq Δ Ca (fun _ _ h => StageStability.rees_antitone _ h) θ ι hι
          (hasDegree_rees_coeffGens Δ _ S ι hι θ hθ) _ _ (ih z0 hz0)
        exact hanti (by rw [hm]; linarith) this
      · have h1 : z0 ∈ Ca (b - m * ι) := mem_rees_coeffGens_of_mem_words Δ _ S ι hgb hz0
        have h2 := hasDegree_rees_coeffGens Δ _ S ι hι θ'' hθ' _ _ h1
        exact le_saturation hq _ (StageStability.rees_antitone _ (by rw [hm]; linarith) h2)
      · exact Ideal.mul_mem_left _ _ (hanti (by rw [hm]; nlinarith) (ih z0 hz0))
  apply act_rees_mem_of_act_gens_mem Δ _ (fun e => saturation q hq (Ca e)) (fun _ _ h => hanti h)
    (fun e => le_saturation hq _) ?_ (Yf t) d hd ?_
  · intro e f y hy z ⟨v, hv, hvz⟩
    refine ⟨v, hv, ?_⟩
    have : v * (y * z) = y * (v * z) := by ring
    rw [this]
    exact StageStability.rees_mul_le_rees_add _ e f (Ideal.mul_mem_mul hy hvz)
  · rintro p ⟨g, b, m, hgb, hz, hp2, _⟩
    rw [hp2]
    exact hanti (by linarith) (W g b hgb m p.1 hz)

end Y

lemma stableAt_cof_succ (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q)
    (xs : List M) (hc : Δ.IsContactSystem q xs)
    (hCII : ∀ k < xs.length, ∀ η ∈ Δ.fieldsVanishingOn (xs.drop (k + 1)), ∀ e, ∀ y ∈ reesOfGens (Δ.stageGens q xs) e,
      Δ.action η y ∈ saturation q hq (reesOfGens (Δ.stageGens q xs) (e - recipWithTop (Δ.stageInvariant q (xs.drop k)))))
    (a : WithTop ℚ) (ha : 0 < a) (haj : Δ.stageInvariant q xs ≤ a) :
    ∀ k < xs.length, Δ.StableAt q (Δ.stageCoeffRees q xs a) (Δ.fieldsVanishingOn (xs.drop (k + 1)))
      (recipWithTop (Δ.stageInvariant q (xs.drop k))) := by
  obtain ⟨u, hu, Yf, hYf⟩ := exists_dual_derivations_of_isContactSystem hq hc
  have hanch := hD.2.2
  set ι := recipWithTop a with hιdef
  have hι : 0 ≤ ι := recipWithTop_nonneg_of_pos ha
  set Ca := reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) ι) with hCa
  have hposd : ∀ n, 0 < Δ.stageInvariant q (xs.drop n) := fun n => a_pos hR (isContactSystem_drop xs hc n)
  have hd : ∀ n, 0 ≤ recipWithTop (Δ.stageInvariant q (xs.drop n)) := fun n => recipWithTop_nonneg_of_pos (hposd n)
  have hYdeg : ∀ l : Fin xs.length, ∀ e, ∀ y ∈ Ca e,
      Δ.action (Yf l) y ∈ saturation q hq (Ca (e - recipWithTop (Δ.stageInvariant q (xs.drop l.1)))) := by
    intro l
    apply hasDegreeAt_dual_derivation Δ hq xs u Yf hanch hu hYf (Δ.stageGens q xs) ι hι l _ (hd l.1)
    intro e y hy
    exact saturation_mono hq (rees_le_rees_coeffGens Δ _ _ (positiveDegreeGens_s Δ q xs) ι _)
      (hCII l.1 l.2 (Yf l) (dual_derivation_mem_g_drop Δ xs u Yf hYf l) e y hy)
  intro k hk η hη e y hy
  change y ∈ Ca e at hy
  show Δ.action η y ∈ saturation q hq (Ca (e - recipWithTop (Δ.stageInvariant q (xs.drop k))))
  have hθ := unit_smul_sub_sum_mem_g Δ xs u Yf hYf η
  set θ := u • η - ∑ l, Δ.action η (xs.get l) • Yf l
  have hid : u * Δ.action η y = Δ.action θ y + ∑ l, Δ.action η (xs.get l) * Δ.action (Yf l) y := by
    simp only [θ, act_sub_vec, act_smul_vec, act_sum_vec]; ring
  apply mem_saturation_of_mul hq hu
  rw [hid]
  refine add_mem ?_ (Submodule.sum_mem _ fun l _ => ?_)
  · have h1 := hasDegree_rees_coeffGens Δ _ (Δ.stageGens q xs) ι hι θ hθ e y hy
    have hle : ι ≤ recipWithTop (Δ.stageInvariant q (xs.drop k)) :=
      recipWithTop_antitone (hposd k) (le_trans (a_drop_le hR xs hc k) haj)
    exact le_saturation hq _ (StageStability.rees_antitone _ (by linarith) h1)
  · by_cases hlk : l.1 ≤ k
    · have hle : recipWithTop (Δ.stageInvariant q (xs.drop l.1)) ≤ recipWithTop (Δ.stageInvariant q (xs.drop k)) :=
        recipWithTop_antitone (hposd k) (a_drop_antitone hR hc hlk)
      exact Ideal.mul_mem_left _ _ (saturation_mono hq (StageStability.rees_antitone _ (by linarith)) (hYdeg l e y hy))
    · have h0 : Δ.action η (xs.get l) = 0 :=
        hη _ (get_mem_drop_succ xs ⟨k, hk⟩ l (by show k < l.1; omega))
      rw [h0, zero_mul]; exact zero_mem _

theorem stableAt_cof (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) :
    ∀ xs : List M, Δ.IsContactSystem q xs → ∀ a : WithTop ℚ, 0 < a → Δ.stageInvariant q xs ≤ a →
      ∀ k < xs.length, Δ.StableAt q (Δ.stageCoeffRees q xs a) (Δ.fieldsVanishingOn (xs.drop (k + 1)))
        (recipWithTop (Δ.stageInvariant q (xs.drop k)))
  | [], _, _, _, _, k, hk => absurd hk (by simp)
  | x :: xs, hc, a, ha, haj, k, hk => by
    have hc' := (isContactSystem_cons hc).1
    have hpos : 0 < Δ.nextStageInvariant q xs := lt_of_lt_of_le (a_pos hR hc') (a_le_nextStageInvariant hR hc')
    apply stableAt_cof_succ Δ hD q hq hR (x :: xs) hc _ a ha haj k hk
    intro k hk η hη e y hy
    cases k with
    | zero =>
      have hη' : η ∈ Δ.fieldsVanishingOn xs := hη
      exact le_saturation hq _ (hasDegree_rees_coeffGens Δ (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs))
        (recipWithTop_nonneg_of_pos hpos) η hη' e y hy)
    | succ k =>
      have hk' : k < xs.length := by simpa using hk
      exact stableAt_cof Δ hD q hq hR xs hc' (Δ.nextStageInvariant q xs) hpos (a_le_nextStageInvariant hR hc') k hk' η hη e y hy

theorem reesClosureIsLeastStable : AnyUniverse.ReesClosureIsLeastStable.{u} := by
  intro M _ Δ q hD hq hR xs hc a ha
  have hι : 0 ≤ recipWithTop a := recipWithTop_nonneg_of_pos ha
  refine ⟨⟨isReesFiltration_rees _, rees_le_rees_coeffGens Δ _ _ (positiveDegreeGens_s Δ q xs) _, fun η hη =>
    hasDegree_rees_coeffGens Δ _ _ _ hι η hη, fun C' hC hS hst e => rees_coeffGens_le_of_stable Δ _ _ _ C' hC hS hst e⟩,
    fun a' haa' e => rees_coeffGens_mono_of_le Δ _ _ (recipWithTop_antitone ha haa') e, fun haj k hk =>
    stableAt_cof Δ hD q hq hR xs hc a ha haj k hk⟩

end Foliation.AllRanks.Resolution.StageStability

end
