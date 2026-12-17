import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Mixed.LogGerm.Optimal
import LargeCharacteristic.CentreIdealFacts

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logLiftOpt_exists_sub_mem {V S : Type*} [CommRing V] [CommRing S] (Φ : V →+* S)
    {m : ℕ} (x : Fin m → S) (hsurj : Function.Surjective (MvPolynomial.eval₂Hom Φ x)) (z : S) :
    ∃ v : V, z - Φ v ∈ Ideal.span (Set.range x) := by
  obtain ⟨P, rfl⟩ := hsurj z
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a, by simp⟩
  | add p q hp hq =>
    obtain ⟨v, hv⟩ := hp
    obtain ⟨v', hv'⟩ := hq
    refine ⟨v + v', ?_⟩
    have h : MvPolynomial.eval₂Hom Φ x (p + q) - Φ (v + v') =
        (MvPolynomial.eval₂Hom Φ x p - Φ v) + (MvPolynomial.eval₂Hom Φ x q - Φ v') := by
      rw [map_add, map_add]
      ring
    rw [h]
    exact Ideal.add_mem _ hv hv'
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, map_mul, MvPolynomial.eval₂Hom_X']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem logLiftOpt_coeff_single_mul {σ κ : Type*} [Field κ] (k : σ)
    (a v : MvPowerSeries σ κ) (hv : MvPowerSeries.constantCoeff v = 0) :
    MvPowerSeries.coeff (Finsupp.single k 1) (a * v) =
      MvPowerSeries.constantCoeff a * MvPowerSeries.coeff (Finsupp.single k 1) v := by
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by rfl, Finset.sum_pair (by decide)]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hv]

private theorem logLiftOpt_card_le {σ : Type*} {S : Type*} [CommRing S]
    [IsLocalRing S] {κ : Type*} [Field κ] {Φ : MvPowerSeries σ κ →+* S}
    {m : ℕ} (x : Fin m → S) (hxm : ∀ i, x i ∈ maximalIdeal S)
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom Φ x))
    (I : Ideal (MvPowerSeries σ κ))
    (hI : ∀ h, Φ h ∈ Ideal.span (Set.range x) ⊔ I.map Φ → h ∈ I)
    {τ : Type*} [Fintype τ] (k : τ → σ) (hk : Function.Injective k)
    (hU : ∀ h ∈ I, ∀ t, MvPowerSeries.coeff (Finsupp.single (k t) 1) h = 0)
    {ι : Type*} [Fintype ι] (gen : ι → S) (hgen : ∀ l, gen l ∈ maximalIdeal S)
    (hX : ∀ t, Φ (MvPowerSeries.X (k t)) ∈
      Ideal.span (Set.range gen) ⊔ (Ideal.span (Set.range x) ⊔ I.map Φ)) :
    Fintype.card τ ≤ Fintype.card ι := by
  classical
  set J := Ideal.span (Set.range x) ⊔ I.map Φ with hJ
  have hxJ : Ideal.span (Set.range x) ≤ J := le_sup_left
  have hxM : Ideal.span (Set.range x) ≤ maximalIdeal S :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxm i)
  have hc : ∀ t, ∃ c : ι → S, Φ (MvPowerSeries.X (k t)) - ∑ l, c l * gen l ∈ J := by
    intro t
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hX t)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hy
    refine ⟨c, ?_⟩
    have h : Φ (MvPowerSeries.X (k t)) - ∑ l, c l * gen l = z := by
      rw [← hyz, ← hc]
      simp only [smul_eq_mul]
      ring
    rw [h]
    exact hz
  choose c hc using hc
  choose v hv using fun l => logLiftOpt_exists_sub_mem Φ x hsurj (gen l)
  choose A hA using fun (t : τ) (l : ι) => logLiftOpt_exists_sub_mem Φ x hsurj (c t l)
  have hmem : ∀ t, MvPowerSeries.X (k t) - ∑ l, A t l * v l ∈ I := by
    intro t
    apply hI
    have h2 : ∀ l, (c t l - Φ (A t l)) * gen l + Φ (A t l) * (gen l - Φ (v l)) =
        c t l * gen l - Φ (A t l) * Φ (v l) := fun l => by ring
    have h1 : Φ (MvPowerSeries.X (k t) - ∑ l, A t l * v l) =
        (Φ (MvPowerSeries.X (k t)) - ∑ l, c t l * gen l) +
          ∑ l, ((c t l - Φ (A t l)) * gen l + Φ (A t l) * (gen l - Φ (v l))) := by
      rw [Finset.sum_congr rfl (fun l _ => h2 l), Finset.sum_sub_distrib, map_sub, map_sum]
      simp only [map_mul]
      ring
    rw [h1]
    refine Ideal.add_mem _ (hc t) (Ideal.sum_mem _ fun l _ => Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (hxJ (hA t l))) (Ideal.mul_mem_left _ _ (hxJ (hv l))))
  have hv0 : ∀ l, MvPowerSeries.constantCoeff (v l) = 0 := by
    intro l
    by_contra hne
    have hu : IsUnit (v l) := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne)
    have hm : Φ (v l) ∈ maximalIdeal S := by
      have h : Φ (v l) = gen l - (gen l - Φ (v l)) := by ring
      rw [h]
      exact Ideal.sub_mem _ (hgen l) (hxM (hv l))
    exact (mem_maximalIdeal _).1 hm (hu.map Φ)
  have hcoef : ∀ t t', (if t = t' then (1 : κ) else 0) = ∑ l, MvPowerSeries.constantCoeff (A t l) *
      MvPowerSeries.coeff (Finsupp.single (k t') 1) (v l) := by
    intro t t'
    have h0 := hU _ (hmem t) t'
    rw [map_sub, map_sum, sub_eq_zero, MvPowerSeries.coeff_X] at h0
    simp only [logLiftOpt_coeff_single_mul _ _ _ (hv0 _)] at h0
    rw [← h0]
    by_cases htt : t = t'
    · subst htt
      simp
    · rw [if_neg htt, if_neg]
      intro heq
      exact htt (hk ((Finsupp.single_left_inj one_ne_zero).1 heq)).symm
  let M : Matrix τ ι κ := fun t l => MvPowerSeries.constantCoeff (A t l)
  let B : Matrix ι τ κ := fun l t' => MvPowerSeries.coeff (Finsupp.single (k t') 1) (v l)
  have hMB : M * B = 1 := by
    ext t t'
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (hcoef t t').symm
  calc Fintype.card τ = (1 : Matrix τ τ κ).rank := Matrix.rank_one.symm
    _ = (M * B).rank := by rw [hMB]
    _ ≤ M.rank := Matrix.rank_mul_le_left M B
    _ ≤ Fintype.card ι := Matrix.rank_le_card_width M

private theorem logLiftOpt_psi_mono {N : ℕ} (g : Gauge N) {σ : Type*} [Fintype σ] {w w' : σ → ℝ}
    (h : ∀ s, w s ≤ w' s) : g.psi w ≤ g.psi w' := by
  unfold Gauge.psi
  exact ciSup_mono (Set.finite_range _).bddAbove fun ι =>
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (g.pos _).le

private theorem logLiftOpt_psi_comp_le {N : ℕ} (g : Gauge N) {a a' : ℕ} (ha' : a' ≤ N)
    {w' : Fin a' → ℝ} (hw' : ∀ j, 0 ≤ w' j) {π : Fin a → Fin a'} (hπ : Function.Injective π) :
    g.psi (w' ∘ π) ≤ g.psi w' := by
  classical
  let e : Fin a ⊕ ((Set.range π)ᶜ : Set (Fin a')) ≃ Fin a' :=
    (Equiv.sumCongr (Equiv.ofInjective π hπ) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range π))
  have hcard : Fintype.card (Fin a) + Fintype.card ((Set.range π)ᶜ : Set (Fin a')) ≤ N := by
    rw [← Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin]
    exact ha'
  have h1 := g.psi_sum_elim_zero (w := w' ∘ π) (fun j => hw' (π j)) hcard
  rw [← h1, ← g.psi_comp_equiv e w']
  refine logLiftOpt_psi_mono g fun z => ?_
  rcases z with j | t
  · simp [e, Equiv.Set.sumCompl_apply_inl, Equiv.ofInjective_apply]
  · simp only [Sum.elim_inr, Pi.zero_apply, Function.comp_apply]
    exact hw' _

private theorem logLiftOpt_psi_le_of_card {N : ℕ} (g : Gauge N) {a a' : ℕ} (ha' : a' ≤ N)
    {w : Fin a → ℝ} {w' : Fin a' → ℝ} (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 ≤ w' j)
    (hcount : ∀ r : ℝ, 0 < r → (Finset.univ.filter fun j => r ≤ w j).card ≤
      (Finset.univ.filter fun j => r ≤ w' j).card) :
    g.psi w ≤ g.psi w' := by
  classical
  obtain ⟨π, hπ, hπw⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun j => Finset.univ.filter fun k => w j ≤ w' k)).1 (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      obtain ⟨j₀, hj₀, hmin⟩ := s.exists_min_image w hs
      calc s.card ≤ (Finset.univ.filter fun j => w j₀ ≤ w j).card :=
            Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin j hj⟩
        _ ≤ (Finset.univ.filter fun k => w j₀ ≤ w' k).card := hcount _ (hw j₀)
        _ ≤ (s.biUnion fun j => Finset.univ.filter fun k => w j ≤ w' k).card :=
            Finset.card_le_card (Finset.subset_biUnion_of_mem
              (fun j => Finset.univ.filter fun k => w j ≤ w' k) hj₀))
  refine (logLiftOpt_psi_mono g fun j => ?_).trans (logLiftOpt_psi_comp_le g ha' hw' hπ)
  exact (Finset.mem_filter.1 (hπw j)).2

private theorem logLiftOpt_mk_mem {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} [Nontrivial (logStratum D e)] {d : D} (hd : d ∈ maximalIdeal D) :
    logStratumMk D e d ∈ maximalIdeal (logStratum D e) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨v, hv, -⟩ := isUnit_iff_exists.1 hu
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hne : (Ideal.span (Set.range e)).radical ≠ ⊤ := fun h =>
    not_subsingleton (logStratum D e) (Ideal.Quotient.subsingleton_iff.2 h)
  have h1 : d * y - 1 ∈ (Ideal.span (Set.range e)).radical := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
    exact sub_eq_zero.2 hv
  have h2 : (1 : D) ∈ maximalIdeal D := by
    have h3 : (1 : D) = d * y - (d * y - 1) := by ring
    rw [h3]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hd) (le_maximalIdeal hne h1)
  exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 h2)

private theorem logLiftOpt_map_filtration {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    {κ : Type*} [Field κ] {Φ : MvPowerSeries (Fin (a + f)) κ →+* logStratum D e}
    (hΦX : ∀ k, Φ (MvPowerSeries.X k) = Fin.append (fun j => logStratumMk D e (Y j))
      (fun i => logStratumMk D e (u i)) k)
    (hW : ∀ k, 0 ≤ Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) k)
    (ε : Fin s → ℝ) (r : ℝ) {z : D} (hz : z ∈ logFiltration (e := e) x Y w ε r) :
    logStratumMk D e z ∈ Ideal.span (Set.range fun i => logStratumMk D e (x i)) ⊔
      ((Centre.standard (k := κ) (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))
        hW).ideal r).map Φ := by
  classical
  suffices h : logFiltration (e := e) x Y w ε r ≤ (Ideal.span (Set.range fun i =>
      logStratumMk D e (x i)) ⊔ ((Centre.standard (k := κ) (Fin.append (fun j => (w j : ℝ))
        (fun _ : Fin f => (0 : ℝ))) hW).ideal r).map Φ).comap (logStratumMk D e) from h hz
  rw [logFiltration, Ideal.span_le]
  rintro _ ⟨α, β, γ, hr, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap]
  by_cases hα : ∃ i, α i ≠ 0
  · obtain ⟨i, hi⟩ := hα
    rw [map_mul, map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_sup_left ?_))
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ (Nat.pos_of_ne_zero hi)
  by_cases hγ : ∃ j, γ j ≠ 0
  · obtain ⟨j, hj⟩ := hγ
    have he : logStratumMk D e (e j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩))
    have h0 : logStratumMk D e (∏ j, e j ^ γ j) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [map_pow, he, zero_pow hj])
    rw [map_mul, h0, mul_zero]
    exact Ideal.zero_mem _
  simp only [not_exists, not_not] at hα hγ
  have hxα : ∏ i, x i ^ α i = 1 := Finset.prod_eq_one fun i _ => by rw [hα i, pow_zero]
  have heγ : ∏ j, e j ^ γ j = 1 := Finset.prod_eq_one fun j _ => by rw [hγ j, pow_zero]
  have hr' : r ≤ ∑ j, (β j : ℝ) * (w j : ℝ) := by simpa [hα, hγ] using hr
  rw [hxα, heγ, one_mul, mul_one]
  refine Ideal.mem_sup_right ?_
  let b : Fin (a + f) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.append β (fun _ : Fin f => 0))
  have hb : r ≤ exponentWeight (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ))) b := by
    rw [exponentWeight, Fin.sum_univ_add]
    simpa [b] using hr'
  have hmon := (Centre.standard (k := κ) _ hW).familyMonomial_mem_ideal hb
  have himg : Φ (familyMonomial (Centre.standard (k := κ) _ hW).Y b) =
      logStratumMk D e (∏ j, Y j ^ β j) := by
    simp [familyMonomial, Centre.standard, b, hΦX, Fin.prod_univ_add, map_prod]
  rw [← himg]
  exact Ideal.mem_map_of_mem Φ hmon

theorem logLiftOpt_psi_le {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    {w : Fin a → ℚ}
    (hgen : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞)) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ i, x i ∈ logDIdeal D e g g r)
    (hY : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ j, r ≤ (w j : ℝ) → Y j ∈ logDIdeal D e g g r) :
    ENNReal.ofReal (g.psi fun j => (w j : ℝ)) ≤ logInv1 D e g := by
  classical
  by_cases hS : Nontrivial (logStratum D e)
  swap
  · rw [logInv1, dif_neg hS]
    exact le_top
  obtain ⟨⟨m', a', f', x', Y', u', w', hL', hε'⟩, -, -⟩ := logEpStar_spec g hg hD
  have hFF := (logDIdeal_eq g hg hD hL' hε').1
  obtain ⟨hgen', hdim', hw', hψ', hx'⟩ := hL'
  obtain ⟨ι₀, Φ, F, -, -, hΦX, hΦ, hsurj, hF, hadm⟩ :=
    logStratumInv_exists_data hD hgen' hdim' hw' hx'
  have hW' := logStratumInv_weights_nonneg (f := f') hw'
  have hsum : a + f = a' + f' := by
    have h := hdim.symm.trans hdim'
    have h' : (a + f + s : ℕ) = a' + f' + s := by exact_mod_cast h
    omega
  have hN : a' ≤ N₀ := by
    obtain ⟨n, hn, hDn, -⟩ := hD.equidimensional
    have h := hDn.symm.trans hdim'
    have h' : n = a' + f' + s := by exact_mod_cast h
    omega
  have hmD : ∀ d ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, d ∈ maximalIdeal D :=
    fun d hd => hgen ▸ Ideal.subset_span hd
  have hmD' : ∀ d ∈ Set.range x' ∪ Set.range Y' ∪ Set.range u' ∪ Set.range e,
      d ∈ maximalIdeal D := fun d hd => hgen' ▸ Ideal.subset_span hd
  have hcount : ∀ r : ℝ, 0 < r → r ≤ 1 → (Finset.univ.filter fun j => r ≤ (w j : ℝ)).card ≤
      (Finset.univ.filter fun j => r ≤ (w' j : ℝ)).card := by
    intro r hr hr1
    have hJ : ∀ z ∈ logDIdeal D e g g r, logStratumMk D e z ∈
        Ideal.span (Set.range fun i => logStratumMk D e (x' i)) ⊔
          ((Centre.standard _ hW').ideal r).map Φ := fun z hz => by
      rw [hFF r hr hr1] at hz
      exact logLiftOpt_map_filtration hΦX hW' _ r hz
    let gen : {j : Fin a // (w j : ℝ) < r} ⊕ Fin f → logStratum D e :=
      Sum.elim (fun j => logStratumMk D e (Y j.1)) (fun i => logStratumMk D e (u i))
    have hspan : ∀ d ∈ maximalIdeal D, logStratumMk D e d ∈ Ideal.span (Set.range gen) ⊔
        (Ideal.span (Set.range fun i => logStratumMk D e (x' i)) ⊔
          ((Centre.standard _ hW').ideal r).map Φ) := by
      intro d hd
      rw [← hgen] at hd
      suffices h : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) ≤
          (Ideal.span (Set.range gen) ⊔ (Ideal.span (Set.range fun i => logStratumMk D e (x' i)) ⊔
            ((Centre.standard _ hW').ideal r).map Φ)).comap (logStratumMk D e) from h hd
      rw [Ideal.span_le]
      intro d hd
      rw [SetLike.mem_coe, Ideal.mem_comap]
      rcases hd with (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
      · exact Ideal.mem_sup_right (hJ _ (hx r hr hr1 i))
      · by_cases hj : (w j : ℝ) < r
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self (f := gen) (Sum.inl ⟨j, hj⟩)))
        · exact Ideal.mem_sup_right (hJ _ (hY r hr hr1 j (not_lt.1 hj)))
      · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self (f := gen) (Sum.inr i)))
      · rw [Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.le_radical (Ideal.subset_span (Set.mem_range_self j)))]
        exact Ideal.zero_mem _
    let k : {j : Fin a' // (w' j : ℝ) < r} ⊕ Fin f' → Fin (a' + f') :=
      Sum.elim (fun j => Fin.castAdd f' j.1) (fun i => Fin.natAdd a' i)
    have hk : Function.Injective k := by
      rintro (⟨j, hj⟩ | i) (⟨j', hj'⟩ | i') h <;>
        simp only [k, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd] at h
      · exact congrArg Sum.inl (Subtype.ext (Fin.ext h))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    have hτ := logLiftOpt_card_le (Φ := Φ) (fun i => logStratumMk D e (x' i))
      (fun i => logLiftOpt_mk_mem (hmD' _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))) hsurj
      ((Centre.standard _ hW').ideal r)
      (fun h hh => Descent.liftProjection_mem_ideal_of_mem hΦ _ hF hadm hr.le hr1
        (by simpa using hh)) k hk
      (fun h hh t => by
        rw [(Centre.standard _ hW').mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl)] at hh
        by_contra hne
        have h1 := hh (Finsupp.single (k t) 1) (by simpa using hne)
        rw [exponentWeight_single] at h1
        rcases t with ⟨j, hj⟩ | i
        · simp [k, Centre.standard] at h1
          linarith
        · simp [k, Centre.standard] at h1
          linarith)
      gen
      (fun l => by
        rcases l with ⟨j, -⟩ | i
        · exact logLiftOpt_mk_mem (hmD _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
        · exact logLiftOpt_mk_mem (hmD _ (Or.inl (Or.inr ⟨i, rfl⟩))))
      (fun t => by
        rcases t with ⟨j, -⟩ | i
        · simp only [k, Sum.elim_inl]
          rw [hΦX, Fin.append_left]
          exact hspan _ (hmD' _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
        · simp only [k, Sum.elim_inr]
          rw [hΦX, Fin.append_right]
          exact hspan _ (hmD' _ (Or.inl (Or.inr ⟨i, rfl⟩))))
    simp only [Fintype.card_sum, Fintype.card_subtype, Fintype.card_fin] at hτ
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin a => r ≤ (w j : ℝ))
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin a' => r ≤ (w' j : ℝ))
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hcount' : ∀ r : ℝ, 0 < r → (Finset.univ.filter fun j => r ≤ (w j : ℝ)).card ≤
      (Finset.univ.filter fun j => r ≤ (w' j : ℝ)).card := by
    intro r hr
    by_cases hr1 : r ≤ 1
    · exact hcount r hr hr1
    · have h0 : (Finset.univ.filter fun j => r ≤ (w j : ℝ)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun j _ hj => hr1 (hj.trans ?_)
        exact_mod_cast (hw j).2
      rw [h0, Finset.card_empty]
      exact Nat.zero_le _
  have hψ : g.psi (fun j => (w j : ℝ)) ≤ g.psi (fun j => (w' j : ℝ)) :=
    logLiftOpt_psi_le_of_card g hN (fun j => by exact_mod_cast (hw j).1)
      (fun j => by exact_mod_cast (hw' j).1.le) hcount'
  rw [← hψ']
  exact ENNReal.ofReal_le_ofReal hψ

end LargeCharacteristic.Mixed

end
