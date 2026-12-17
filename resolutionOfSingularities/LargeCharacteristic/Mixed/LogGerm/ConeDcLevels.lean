import LargeCharacteristic.Mixed.LogGerm.ConeDc
import LargeCharacteristic.Mixed.LogGerm.ConeStratum

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem coneDcLevels_rename_congr {σ τ R : Type*} [CommRing R] (f₁ f₂ : σ → τ)
    [Filter.TendstoCofinite f₁] [Filter.TendstoCofinite f₂] (h : f₁ = f₂) (v : MvPowerSeries σ R) :
    MvPowerSeries.rename f₁ v = MvPowerSeries.rename f₂ v := by
  subst h
  rfl

theorem coneDcLevels_inv_rename_inl {p N : ℕ} [Fact p.Prime] {σ ι : Type*} {k : Type*}
    [Fintype σ] [Finite ι] [Field k] [CharP k p] [NeZero N] (g : Gauge N) (hg : g.Good p) :
    ∀ r : ℕ, Fintype.card σ + r ≤ N → ∀ F : MonicSystem (MvPowerSeries σ k) ι,
      (F.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin r)).toRingHom).inv g = F.inv g
  | 0, _, F => by
    have h := MonicSystem.inv_map_ringEquiv F
      (MvPowerSeries.renameEquiv k (Equiv.sumEmpty σ (Fin 0)).symm).toRingEquiv
      (Equiv.sumEmpty σ (Fin 0)).symm g
    rw [← h]
    rfl
  | r + 1, hN, F => by
    have hinv := coneDcLevels_inv_rename_inl g hg r (by omega) F
    have hc : Fintype.card (σ ⊕ Fin r) ≤ N := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hc₁ : Fintype.card (σ ⊕ Fin r) + 1 ≤ N := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hinv₂ := MonicSystem.inv_extendVar
      (F.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin r)).toRingHom) g hg hc hc₁
    let q : Option (σ ⊕ Fin r) ≃ σ ⊕ Fin (r + 1) :=
      (Equiv.optionEquivSumPUnit (σ ⊕ Fin r)).trans ((Equiv.sumAssoc σ (Fin r) Unit).trans
        (Equiv.sumCongr (Equiv.refl σ)
          ((Equiv.sumCongr (Equiv.refl (Fin r)) finOneEquiv.symm).trans finSumFinEquiv)))
    have hq : ∀ s, q (some (Sum.inl s)) = Sum.inl s := fun s => by simp [q]
    let α : MvPowerSeries (Option (σ ⊕ Fin r)) k ≃+* MvPowerSeries (σ ⊕ Fin (r + 1)) k :=
      (MvPowerSeries.renameEquiv k q).toRingEquiv
    have hinv₃ := MonicSystem.inv_map_ringEquiv
      ((F.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin r)).toRingHom).map
        (extendVar (σ ⊕ Fin r) k).toRingHom) α q g
    have hhom : (α.toRingHom.comp (extendVar (σ ⊕ Fin r) k).toRingHom).comp
        (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin r)).toRingHom =
          (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (r + 1))).toRingHom := by
      refine RingHom.ext fun v => ?_
      show MvPowerSeries.rename q (extendVar (σ ⊕ Fin r) k
        (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin r) v)) = _
      rw [MonicSystem.scaling_extendVar_eq_rename, MvPowerSeries.rename_rename,
        MvPowerSeries.rename_rename]
      exact coneDcLevels_rename_congr _ _ (funext hq) v
    rw [← hinv, ← hinv₂, ← hinv₃, MonicSystem.map_map, MonicSystem.map_map, hhom]

private theorem coneDcLevels_map_congr {V V' ι : Type*} [CommRing V] [CommRing V'] [Nontrivial V']
    (F : MonicSystem V ι) (φ₁ φ₂ : V →+* V')
    (h : ∀ i n, φ₁ ((F.f i).coeff n) = φ₂ ((F.f i).coeff n)) : F.map φ₁ = F.map φ₂ := by
  obtain ⟨deg, f, monic, nd, dp⟩ := F
  simp only [MonicSystem.map, MonicSystem.mk.injEq, true_and]
  funext i
  ext n
  simp only [Polynomial.coeff_map]
  exact h i n

section ConeDcLevelsSupport

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

private theorem coneDcLevels_support (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x Y w)
    [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F)
    (hhom : ∀ i l (b : LogConeVar a nE →₀ ℕ), l ≤ F.deg → b ∈ ((F.f i).coeff (F.deg - l)).support →
        ∑ j, b (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 = l * N)
    (i : Fin m) (n : ℕ) (b : LogConeVar a nE →₀ ℕ) (hb : b ∈ ((F.f i).coeff n).support) :
    (∀ j, b (Sum.inr j) = 0) ∧ ((F.deg - n : ℕ) : ℝ) ≤ ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) := by
  have hdeg := F.natDegree_eq i
  rcases lt_trichotomy n F.deg with hn | hn | hn
  · set l := F.deg - n with hl
    have hl1 : 1 ≤ l := by omega
    have hnl : n = F.deg - l := by omega
    rw [hnl] at hb
    have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
    have hwj : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by
      rw [hS.w_eq j]
      push_cast
      ring
    have ht₀pos : 0 < t₀ := by linarith
    set t₁ : ℝ := 1 - 1 / t₀ with ht₁
    have ht₁pos : 0 < t₁ := by
      rw [ht₁, sub_pos, div_lt_one ht₀pos]
      exact ht₀
    have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ t₁ →
        (fun j => (nE j : ℝ) / N + t * (-((nE j : ℝ) / N))) ∈ logOmega (e := e) x Y w := by
      intro t ht0 ht1
      have hδ : ∀ j, 0 ≤ (1 - t - 1 / t₀) * ((nE j : ℝ) / N) := fun j =>
        mul_nonneg (by linarith) (by positivity)
      have h := logOmega_add_nonneg (e := e) hmem hδ
      convert h using 1
      funext j
      simp only [Pi.add_apply]
      ring
    have hseg' := logCompare_segment g hS hpos (fun j => -((nE j : ℝ) / N)) ht₁pos hseg F hF i l hl1
      (by omega) b hb
    have hh := hhom i l b (by omega) hb
    have hh' : (∑ j, (b (Sum.inl j) : ℝ) * nY j +
        ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * nE j.1) = (l : ℝ) * N := by
      exact_mod_cast hh
    have hY : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) = (∑ j, (b (Sum.inl j) : ℝ) * nY j) / N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hwj]
      ring
    have hE : ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) *
        ((nE j.1 : ℝ) / N + t₁ * -((nE j.1 : ℝ) / N)) =
        (1 / t₀) * ((∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * nE j.1) / N) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht₁]
      ring
    rw [hY, hE] at hseg'
    set SY := ∑ j, (b (Sum.inl j) : ℝ) * nY j with hSY
    set SE := ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * nE j.1 with hSE
    have hSE0 : 0 ≤ SE := Finset.sum_nonneg fun j _ => by positivity
    have h1 : SY / N + SE / N = l := by
      rw [← add_div, hh']
      field_simp
    have h4 : SE / N ≤ 0 := by
      have h3 : 0 < 1 - 1 / t₀ := ht₁pos
      nlinarith
    have h5 : SE ≤ 0 := by
      have := (div_le_iff₀ hN).1 h4
      linarith
    have hzero : SE = 0 := le_antisymm h5 hSE0
    refine ⟨fun j => ?_, ?_⟩
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hzero j
        (Finset.mem_univ j)
      have hnE : (nE j.1 : ℝ) ≠ 0 := by exact_mod_cast (hpos j.1).ne'
      rcases mul_eq_zero.1 hall with h | h
      · exact_mod_cast h
      · exact absurd h hnE
    · rw [hY]
      rw [hzero, zero_div, add_zero] at h1
      rw [h1]
  · subst hn
    have h1 : (F.f i).coeff F.deg = 1 := by
      have := (F.monic i).coeff_natDegree
      rwa [hdeg] at this
    rw [h1, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hb
    have hb0 : b = 0 := by
      by_contra h
      exact hb (if_neg (Ne.symm h))
    subst hb0
    refine ⟨fun j => rfl, ?_⟩
    simp
  · have h0 : (F.f i).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0] at hb
    simp at hb

end ConeDcLevelsSupport

section ConeDcLevelsCentre

variable {a : ℕ} {S ρ τ : Type} [Fintype S] [Fintype ρ] [Fintype τ] {K : Type*} [Field K]

def coneDcLevelsWeight (E : (Fin a ⊕ S) ⊕ ρ ≃ τ) (w : Fin a → ℝ) (t : τ) : ℝ :=
  Sum.elim (Sum.elim w 0) 0 (E.symm t)

theorem coneDcLevelsWeight_nonneg (E : (Fin a ⊕ S) ⊕ ρ ≃ τ) {w : Fin a → ℝ} (hw : ∀ j, 0 ≤ w j)
    (t : τ) : 0 ≤ coneDcLevelsWeight E w t := by
  unfold coneDcLevelsWeight
  rcases E.symm t with (j | j) | i
  · exact hw j
  · exact le_rfl
  · exact le_rfl

private theorem coneDcLevels_weight_apply (E : (Fin a ⊕ S) ⊕ ρ ≃ τ) (w : Fin a → ℝ)
    (z : (Fin a ⊕ S) ⊕ ρ) : coneDcLevelsWeight E w (E z) = Sum.elim (Sum.elim w 0) 0 z := by
  simp [coneDcLevelsWeight]

private theorem coneDcLevels_exponentWeight (E : (Fin a ⊕ S) ⊕ ρ ≃ τ) (w : Fin a → ℝ)
    (b : τ →₀ ℕ) : exponentWeight (coneDcLevelsWeight E w) b =
      ∑ j, (b (E (Sum.inl (Sum.inl j))) : ℝ) * w j := by
  unfold exponentWeight
  rw [← Fintype.sum_equiv E (fun z => (b (E z) : ℝ) * coneDcLevelsWeight E w (E z))
    (fun t => (b t : ℝ) * coneDcLevelsWeight E w t) (fun z => rfl)]
  simp only [coneDcLevels_weight_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

private theorem coneDcLevels_familyMonomial {R : Type*} [CommRing R]
    (φ : MvPowerSeries τ K →+* R) (E : (Fin a ⊕ S) ⊕ ρ ≃ τ) (b : τ →₀ ℕ) :
    φ (familyMonomial MvPowerSeries.X b) =
      ((∏ j, φ (MvPowerSeries.X (E (Sum.inl (Sum.inl j)))) ^ b (E (Sum.inl (Sum.inl j)))) *
        ∏ j, φ (MvPowerSeries.X (E (Sum.inl (Sum.inr j)))) ^ b (E (Sum.inl (Sum.inr j)))) *
        ∏ i, φ (MvPowerSeries.X (E (Sum.inr i))) ^ b (E (Sum.inr i)) := by
  unfold familyMonomial
  rw [map_prod, ← Fintype.prod_equiv E (fun z => φ (MvPowerSeries.X (E z) ^ b (E z)))
    (fun t => φ (MvPowerSeries.X t ^ b t)) (fun z => rfl)]
  simp only [Fintype.prod_sum_type, map_pow]

theorem coneDcLevels_centre_map {R : Type*} [CommRing R] (φ : MvPowerSeries τ K →+* R)
    (E : (Fin a ⊕ S) ⊕ ρ ≃ τ) {w : Fin a → ℝ} (hw : ∀ j, 0 ≤ w j) (Yb : Fin a → R)
    (hφ : ∀ j, φ (MvPowerSeries.X (E (Sum.inl (Sum.inl j)))) = Yb j) (c : ℝ) :
    ((Centre.standard (k := K) (coneDcLevelsWeight E w) (coneDcLevelsWeight_nonneg E hw)).ideal
        c).map φ =
      Ideal.span {z | ∃ β : Fin a → ℕ, c ≤ ∑ j, (β j : ℝ) * w j ∧ z = ∏ j, Yb j ^ β j} := by
  apply le_antisymm
  · rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    change φ (familyMonomial MvPowerSeries.X b) ∈ _
    rw [coneDcLevels_familyMonomial φ E b, mul_assoc]
    simp only [hφ]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨fun j => b (E (Sum.inl (Sum.inl j))), ?_, rfl⟩)
    rw [← coneDcLevels_exponentWeight E w b]
    exact hb
  · rw [Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    let b : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t => Sum.elim (Sum.elim β 0) 0 (E.symm t)
    have hb : ∀ z, b (E z) = Sum.elim (Sum.elim β 0) 0 z := fun z => by
      simp [b]
    have hmem : familyMonomial MvPowerSeries.X b ∈
        (Centre.standard (k := K) (coneDcLevelsWeight E w) (coneDcLevelsWeight_nonneg E hw)).ideal c := by
      refine Centre.familyMonomial_mem_ideal _ ?_
      show c ≤ exponentWeight (coneDcLevelsWeight E w) b
      rw [coneDcLevels_exponentWeight]
      simpa only [hb, Sum.elim_inl] using hβ
    have h := Ideal.mem_map_of_mem φ hmem
    rw [coneDcLevels_familyMonomial φ E b] at h
    simp only [hb, hφ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one] at h
    exact h

theorem coneDcLevels_mem_centre {A : Type*} [CommRing A]
    (Φ : MvPowerSeries (Fin a ⊕ S) A →+* MvPowerSeries τ K) (E : (Fin a ⊕ S) ⊕ ρ ≃ τ)
    (hΦ : ∀ v, Φ (MvPowerSeries.X v) = MvPowerSeries.X (E (Sum.inl v)))
    {w : Fin a → ℝ} (hw : ∀ j, 0 ≤ w j) (l : ℝ) (P : MvPolynomial (Fin a ⊕ S) A)
    (hP : ∀ b ∈ P.support, l ≤ ∑ j, (b (Sum.inl j) : ℝ) * w j) :
    Φ (MvPolynomial.coeToMvPowerSeries.ringHom P) ∈
      (Centre.standard (k := K) (coneDcLevelsWeight E w) (coneDcLevelsWeight_nonneg E hw)).ideal l := by
  rw [P.as_sum, map_sum, map_sum]
  refine Ideal.sum_mem _ fun b hbP => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod_fintype _ _ (fun v => by simp),
    map_prod, map_prod]
  refine Ideal.mul_mem_left _ _ ?_
  let b' : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t => Sum.elim (fun v => b v) 0 (E.symm t)
  have hb' : ∀ z, b' (E z) = Sum.elim (fun v => b v) 0 z := fun z => by
    simp [b']
  have hmem : familyMonomial MvPowerSeries.X b' ∈
      (Centre.standard (k := K) (coneDcLevelsWeight E w) (coneDcLevelsWeight_nonneg E hw)).ideal l := by
    refine Centre.familyMonomial_mem_ideal _ ?_
    show l ≤ exponentWeight (coneDcLevelsWeight E w) b'
    rw [coneDcLevels_exponentWeight]
    simpa only [hb', Sum.elim_inl] using hP b hbP
  have heq : familyMonomial MvPowerSeries.X b' = ∏ v, Φ (MvPolynomial.coeToMvPowerSeries.ringHom
      (MvPolynomial.X v ^ b v)) := by
    have h := coneDcLevels_familyMonomial (RingHom.id (MvPowerSeries τ K)) E b'
    simp only [RingHom.id_apply] at h
    rw [h]
    simp only [hb', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      mul_one, map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, hΦ,
      Fintype.prod_sum_type]
  rw [← heq]
  exact hmem

end ConeDcLevelsCentre

section ConeDcLevelsFrame

def coneDcLevelsReorder (a n : ℕ) (S : Type) : (Fin a ⊕ Fin n) ⊕ S ≃ (Fin a ⊕ S) ⊕ Fin n where
  toFun := Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr) fun j => Sum.inl (Sum.inr j)
  invFun := Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr) fun i => Sum.inl (Sum.inr i)
  left_inv := by rintro ((j | i) | j) <;> rfl
  right_inv := by rintro ((j | j) | i) <;> rfl

theorem coneDcLevels_equiv_rename {A κ K : Type*} [CommRing A] [Field κ] [Field K] {a : ℕ}
    {S : Type} [Fintype S] {n r : ℕ} (α : A ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* K)
    (eS : S ≃ Fin r) (P : MvPolynomial (Fin a) A) :
    coneDcEquiv (Fin a ⊕ S) α β (MvPowerSeries.rename Sum.inl (P : MvPowerSeries (Fin a) A)) =
      MvPowerSeries.rename ((Equiv.sumCongr (Fintype.equivFin (Fin a ⊕ Fin n)).symm eS.symm).trans
          ((coneDcLevelsReorder a n S).trans (Fintype.equivFin ((Fin a ⊕ S) ⊕ Fin n))))
        (MvPowerSeries.rename (Sum.inl : Fin (Fintype.card (Fin a ⊕ Fin n)) → _ ⊕ Fin r)
          (coneDcEquiv (Fin a) α β (P : MvPowerSeries (Fin a) A))) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.coe_C, MvPowerSeries.rename_C, coneDcEquiv_C, MvPowerSeries.rename_map,
      MvPowerSeries.rename_rename]
    congr 1
    refine coneDcLevels_rename_congr _ _ (funext fun i => ?_) _
    simp [coneDcLevelsReorder]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, MvPowerSeries.rename_X,
      coneDcEquiv_X]
    congr 2
    simp [coneDcLevelsReorder]

theorem coneDcLevels_psi {Ng : ℕ} (g : Gauge Ng) {a : ℕ} {S ρ τ : Type} [Fintype S] [Fintype ρ]
    [Fintype τ] (E : (Fin a ⊕ S) ⊕ ρ ≃ τ) {w : Fin a → ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : a + (Fintype.card S + Fintype.card ρ) ≤ Ng) :
    g.psi (coneDcLevelsWeight E w) = g.psi w := by
  have h1 : coneDcLevelsWeight E w = Sum.elim (Sum.elim w 0) 0 ∘ E.symm := rfl
  let G : Fin (a + (Fintype.card S + Fintype.card ρ)) ≃ (Fin a ⊕ S) ⊕ ρ :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin a))
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin S).symm
        (Fintype.equivFin ρ).symm))).trans (Equiv.sumAssoc (Fin a) S ρ).symm)
  have h2 : Sum.elim (Sum.elim w 0) 0 ∘ G =
      Fin.append w (fun _ : Fin (Fintype.card S + Fintype.card ρ) => (0 : ℝ)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun k => ?_) k
    · simp [G]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp [G]
      · simp [G]
  rw [h1, g.psi_comp_equiv, ← g.psi_comp_equiv G, h2, logStratumInv_psi_append g w hw h]

end ConeDcLevelsFrame

section ConeDcLevelsRestrict

variable {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem coneDcLevels_restrict_rename (P : MvPolynomial (Fin a) (logConeBase x Y e N nY nE)) :
    logConeRestrict x Y e N nY nE (MvPolynomial.rename Sum.inl P) =
      (P : MvPowerSeries (Fin a) (logConeBase x Y e N nY nE)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [logConeRestrict, MvPolynomial.rename_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_C, MvPolynomial.coe_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.coe_mul, MvPolynomial.rename_X, MvPolynomial.coe_X]
    simp [logConeRestrict]

end ConeDcLevelsRestrict

section ConeDcLevelsSets

theorem coneDcLevelsWeight_le_one {a : ℕ} {S ρ τ : Type} (E : (Fin a ⊕ S) ⊕ ρ ≃ τ)
    {w : Fin a → ℝ} (hw : ∀ j, w j ≤ 1) (t : τ) : coneDcLevelsWeight E w t ≤ 1 := by
  unfold coneDcLevelsWeight
  rcases E.symm t with (j | j) | i
  · exact hw j
  · exact zero_le_one
  · exact zero_le_one

theorem coneDcLevels_vars {A : Type*} [CommRing A] {a : ℕ} {S : Type}
    (P : MvPolynomial (Fin a ⊕ S) A) (hP : ∀ b ∈ P.support, ∀ j, b (Sum.inr j) = 0) :
    (P.vars : Set (Fin a ⊕ S)) ⊆ Set.range Sum.inl := by
  intro v hv
  rcases v with j | j
  · exact ⟨j, rfl⟩
  · exfalso
    obtain ⟨d, hd, hdj⟩ := (MvPolynomial.mem_vars_iff_mem_support (Sum.inr j)).1 hv
    exact Finsupp.mem_support_iff.1 hdj (hP d hd j)

theorem coneDcLevels_range_eq {ι V R R' : Type*} [CommRing V] [CommRing R] [CommRing R']
    (φ : R →+* R') (φ₀ : V →+* R') (xs : ι → R) :
    (Set.range fun i => φ (xs i) - φ₀ ((0 : ι → V) i)) = φ '' Set.range xs := by
  ext z
  simp only [Pi.zero_apply, map_zero, sub_zero, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

theorem coneDcLevels_monomials_eq {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {a : ℕ}
    (Yb : Fin a → R) (w : Fin a → ℝ) (c : ℝ) :
    {z | ∃ β : Fin a → ℕ, c ≤ ∑ j, (β j : ℝ) * w j ∧ z = ∏ j, φ (Yb j) ^ β j} =
      φ '' {z | ∃ β : Fin a → ℕ, c ≤ ∑ j, (β j : ℝ) * w j ∧ z = ∏ j, Yb j ^ β j} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨_, ⟨β, hβ, rfl⟩, by simp only [map_prod, map_pow]⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, by simp only [map_prod, map_pow]⟩

end ConeDcLevelsSets

section ConeDcLevelsCoeff

variable {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem coneDcLevels_frame_coeff {κ K : Type*} [Field κ] [Field K] {n r : ℕ}
    (α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* K)
    (eS : {j : Fin s // 0 < nE j} ≃ Fin r)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hP : ∀ b ∈ P.support, ∀ j, b (Sum.inr j) = 0) :
    coneDcEquiv (LogConeVar a nE) α β (P : MvPowerSeries (LogConeVar a nE) _) =
      MvPowerSeries.rename ((Equiv.sumCongr (Fintype.equivFin (Fin a ⊕ Fin n)).symm eS.symm).trans
          ((coneDcLevelsReorder a n {j : Fin s // 0 < nE j}).trans
            (Fintype.equivFin (LogConeVar a nE ⊕ Fin n))))
        (MvPowerSeries.rename (Sum.inl : Fin (Fintype.card (Fin a ⊕ Fin n)) → _ ⊕ Fin r)
          (coneDcEquiv (Fin a) α β (logConeRestrict x Y e N nY nE P))) := by
  obtain ⟨P', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P Sum.inl Sum.inl_injective
    (coneDcLevels_vars P hP)
  rw [coneDcLevels_restrict_rename, ← MvPowerSeries.rename_coe]
  exact coneDcLevels_equiv_rename α β eS P'

end ConeDcLevelsCoeff

section ConeDcLevelsAdmissible

theorem coneDcLevels_admissible {A K : Type*} [CommRing A] [Field K] {a : ℕ} {S ρ τ : Type}
    [Fintype S] [Fintype ρ] [Fintype τ] {ι : Type*}
    (F : MonicSystem (MvPolynomial (Fin a ⊕ S) A) ι)
    (Φ : MvPowerSeries (Fin a ⊕ S) A →+* MvPowerSeries τ K) (E : (Fin a ⊕ S) ⊕ ρ ≃ τ)
    (hΦ : ∀ v, Φ (MvPowerSeries.X v) = MvPowerSeries.X (E (Sum.inl v)))
    {w : Fin a → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (hF : ∀ i (l : ℕ) (b : Fin a ⊕ S →₀ ℕ), l ≤ F.deg → b ∈ ((F.f i).coeff (F.deg - l)).support →
      (l : ℝ) ≤ ∑ j, (b (Sum.inl j) : ℝ) * w j) :
    (F.map (Φ.comp MvPolynomial.coeToMvPowerSeries.ringHom)).Admissible 0
      (Centre.standard (k := K) (coneDcLevelsWeight E w) (coneDcLevelsWeight_nonneg E hw)) := by
  refine ⟨coneDcLevelsWeight_le_one E hw1, fun i l _ hlμ => ?_⟩
  simp only [Pi.zero_apply, Polynomial.taylor_zero, MonicSystem.map_f, MonicSystem.map_deg,
    Polynomial.coeff_map, RingHom.comp_apply]
  exact coneDcLevels_mem_centre Φ E hΦ hw (l : ℝ) _ fun b hb => hF i l b hlμ hb

end ConeDcLevelsAdmissible

section ConeDcLevels

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

def logGrRedLevelIdeal (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (w : Fin a → ℚ) (c : ℝ) : Ideal (logGrRed x Y e N nY nE) :=
  Ideal.span (Set.range fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ⊔
    Ideal.span {z | ∃ β : Fin a → ℕ, c ≤ ∑ j, (β j : ℝ) * (w j : ℝ) ∧
      z = ∏ j, logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ^ β j}

set_option maxHeartbeats 6000000 in
theorem logConeDc_dIdeal (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j) {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x Y w)
    [IsDomain (logConeBase x Y e N nY nE)]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) :
    ClassDD.dIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) g c =
      (logGrRedLevelIdeal x Y e N nY nE w c).map
        (algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))) := by
  classical
  have hD := hS.germ
  have := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have hSd := hS.toIsLogConeData
  obtain ⟨hPprime, κ', _, ⟨α⟩⟩ := logConeBase_equiv hSd
  have hPtop : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≠ ⊤ := hPprime.ne_top
  have : IsLocalRing (logConeBase x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hPtop
  have : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hPtop
  have : IsDomain (MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
    NoZeroDivisors.to_isDomain _
  obtain ⟨hG₁, hG₂⟩ := logCompare_split g hS hpos ht₀ hmem
  obtain ⟨hcd, hsurjx⟩ := logGrRed_isConeCompletionData hSd
  have hstruct := coneCompletion_structure (logGrRedGrading x Y e N nY nE) hcd
  obtain ⟨hnoeth, hcompl, ψ, hψ, hfin, htf⟩ := hstruct.2
  obtain ⟨hres, hmax, hposdeg, hspan, hchi⟩ :=
    coneCompletion_baseChange (logGrRedGrading x Y e N nY nE) hcd ψ hψ hfin
  let ι : logConeBase x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE) :=
    (algebraMap (logGrRed x Y e N nY nE) _).comp
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := fun c => by
    have h := congrArg (fun q => q (MvPolynomial.C c)) hψ
    simpa [MvPolynomial.coe_C, ι] using h
  have hψX : ∀ v, ψ (MvPowerSeries.X v) = algebraMap (logGrRed x Y e N nY nE) _
      (logGrRedConeMap x Y e N nY nE (MvPolynomial.X v)) := fun v => by
    have h := congrArg (fun q => q (MvPolynomial.X v)) hψ
    simpa [MvPolynomial.coe_X] using h
  have hbij := coneDcResidue_bijective α ι hres hmax
  let β : κ' ≃+* ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)) :=
    RingEquiv.ofBijective _ hbij
  have hβ : ∀ k, β k = residue _ (ψ (MvPowerSeries.C (α.symm (MvPowerSeries.C k)))) := fun k => by
    rw [hψC]; rfl
  have hXm : ∀ v, ψ (MvPowerSeries.X v) ∈ maximalIdeal _ := fun v => by
    rw [hψX]; exact hposdeg _ _ (hcd.deg_pos v) (hcd.map_X v)
  have hCm : ∀ c ∈ maximalIdeal (logConeBase x Y e N nY nE), ψ (MvPowerSeries.C c) ∈ maximalIdeal _ :=
    fun c hc => by rw [hψC]; exact (hmax c).2 hc
  obtain ⟨hproj, htfv, hpideal⟩ := coneDc_isProjection α β ψ hβ hXm hCm hfin htf
  let Φ := coneDcEquiv (LogConeVar a nE) α β
  let φ := ψ.comp Φ.symm.toRingHom
  have hmD : (maximalIdeal D).map (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))) =
      maximalIdeal (logConeBase x Y e N nY nE) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  let ιD : D →+* coneCompletion (logGrRedGrading x Y e N nY nE) := ι.comp (Ideal.Quotient.mk _)
  have hιD : IsLocalHom ιD := ⟨fun d hd => by
    by_contra hnu
    have h1 : Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d ∈
        maximalIdeal (logConeBase x Y e N nY nE) :=
      hmD ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal d).2 hnu)
    exact (mem_maximalIdeal _).1 ((hmax _).2 h1) hd⟩
  have hinf : Infinite (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) := by
    have := hD.infinite_residueField
    exact Infinite.of_injective _ (ResidueField.map ιD).injective
  have hcharD : ringChar (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) =
      ringChar (ResidueField D) := by
    have h2 : CharP (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
        (ringChar (ResidueField D)) :=
      (RingHom.charP_iff_charP (ResidueField.map ιD) _).1 (ringChar.charP _)
    exact ringChar.eq_iff.2 h2
  have hcardS : Fintype.card {j : Fin s // 0 < nE j} = s := by
    rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun j _ => hpos j), Finset.card_univ,
      Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun j => nE j = 0).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.filter_false_of_mem fun j _ => (hpos j).ne'
  have hafs : a + f + s < N₀ := by
    obtain ⟨n0, hn0, hdimD, -⟩ := hD.equidimensional
    have hdD := hS.lift.2.1
    rw [hdimD] at hdD
    have h0 : n0 = a + f + s := by exact_mod_cast hdD
    omega
  have hdim : ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE)) < (Ng : WithBot ℕ∞) := by
    rw [LocalInvariant.admissibleParameters_ringKrullDim hproj, hNg]
    have hcard : Fintype.card (Fin (Fintype.card (LogConeVar a nE ⊕
        Fin (f + (Finset.univ.filter fun j => nE j = 0).card)))) = a + f + s := by
      simp only [Fintype.card_fin, Fintype.card_sum, hcardS, hfilt]
      omega
    rw [hcard]
    exact_mod_cast hafs
  have hDD : IsClassDD (coneCompletion (logGrRedGrading x Y e N nY nE)) :=
    ⟨hnoeth, hcompl, hinf, ⟨_, φ, hproj, htfv⟩⟩
  obtain ⟨k, hk⟩ := logConeDc_reduction g hS hNg hg hpos (logGrRedSub x Y e N nY nE) hG₁ hG₂ ψ hψ
  have hideal : (maximalIdeal D).map ((ψ.comp MvPowerSeries.C).comp
      (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))))) =
      (maximalIdeal (logConeBase x Y e N nY nE)).map (ψ.comp MvPowerSeries.C) := by
    rw [← Ideal.map_map, hmD]
  have hred : IsReductionProjection (coneCompletion (logGrRedGrading x Y e N nY nE)) φ := by
    refine ⟨hproj, k, ?_⟩
    rw [hpideal, ← hideal]
    exact hk
  let xc : Fin m → coneCompletion (logGrRedGrading x Y e N nY nE) := fun i =>
    algebraMap (logGrRed x Y e N nY nE) _ (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))
  have hfcex := LocalInvariant.exists_isCharacteristicSystem hproj xc
  let fc := hfcex.choose
  have hfc : IsCharacteristicSystem _ φ xc fc := hfcex.choose_spec
  have hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ xc) :=
    coneDc_eval_surjective ψ Φ (algebraMap (logGrRed x Y e N nY nE) _)
      (logGrRedConeMap x Y e N nY nE).toRingHom MvPolynomial.coeToMvPowerSeries.ringHom
      (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) hψ hspan hsurjx
  have hFex := logCone_exists_system hSd
  let F := hFex.choose
  have hF : IsLogConeSystem x Y e N nY nE F := hFex.choose_spec.1
  have hhom := hFex.choose_spec.2.2.1
  have hroots := fun i θ => coneDc_roots Φ ψ hfin (logGrRedConeMap x Y e N nY nE).toRingHom
    hcd.finite (algebraMap (logGrRed x Y e N nY nE) _)
    (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) hchi F
    (fun j θ i => coneDc_system_roots hSd hF j θ i hcd.finite) fc hfc i θ
  have hp : (ringChar (ResidueField D)).Prime := hD.prime_residueChar
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hp⟩
  have : CharP (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
      (ringChar (ResidueField D)) := by
    rw [← hcharD]
    exact ringChar.charP _
  let E := Fintype.equivFin
    (LogConeVar a nE ⊕ Fin (f + (Finset.univ.filter fun j => nE j = 0).card))
  have hw' : ∀ j, 0 ≤ ((w j : ℚ) : ℝ) := fun j => by exact_mod_cast (hS.lift.2.2.1 j).1.le
  let C := Centre.standard (k := ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
    (coneDcLevelsWeight E fun j => ((w j : ℚ) : ℝ)) (coneDcLevelsWeight_nonneg E hw')
  have hW1 : ∀ t, C.w t ≤ 1 :=
    coneDcLevelsWeight_le_one E fun j => by exact_mod_cast (hS.lift.2.2.1 j).2
  have hΦX : ∀ v, Φ.toRingHom (MvPowerSeries.X v) = MvPowerSeries.X (E (Sum.inl v)) :=
    fun v => coneDcEquiv_X α β v
  have hsupp := fun i n b hb => coneDcLevels_support g hS hpos ht₀ hmem hF hhom i n b hb
  have hadmQ : (F.map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom)).Admissible 0 C :=
    coneDcLevels_admissible F Φ.toRingHom E hΦX hw' (fun j => by exact_mod_cast (hS.lift.2.2.1 j).2)
      fun i l b hlμ hb => by simpa only [Nat.sub_sub_self hlμ] using (hsupp i _ b hb).2
  have hadm : fc.Admissible 0 C := coneStratum_admissible_of_roots
    (P := fc) (Q := F.map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom))
    (fun i θ hθ => Polynomial.isRoot_of_mem_roots ((hroots i θ).1 hθ)) hadmQ
  let eS := Fintype.equivFin {j : Fin s // 0 < nE j}
  let Φ' := coneDcEquiv (Fin a) α β
  let q := (Equiv.sumCongr (Fintype.equivFin
      (Fin a ⊕ Fin (f + (Finset.univ.filter fun j => nE j = 0).card))).symm eS.symm).trans
    ((coneDcLevelsReorder a _ {j : Fin s // 0 < nE j}).trans E)
  have hsys : F.map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom) =
      (((F.map (logConeRestrict x Y e N nY nE)).map Φ'.toRingHom).map
        (MvPowerSeries.rename (Sum.inl : Fin (Fintype.card (Fin a ⊕
          Fin (f + (Finset.univ.filter fun j => nE j = 0).card))) →
            _ ⊕ Fin (Fintype.card {j : Fin s // 0 < nE j}))).toRingHom).map
        (MvPowerSeries.renameEquiv (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
          q).toRingEquiv.toRingHom := by
    rw [MonicSystem.map_map, MonicSystem.map_map, MonicSystem.map_map]
    refine coneDcLevels_map_congr F _ _ fun i n' => ?_
    exact coneDcLevels_frame_coeff α β eS _ fun b hb => (hsupp i n' b hb).1
  have hcardτ : Fintype.card (Fin (Fintype.card (Fin a ⊕
      Fin (f + (Finset.univ.filter fun j => nE j = 0).card)))) +
        Fintype.card {j : Fin s // 0 < nE j} ≤ Ng := by
    simp only [Fintype.card_fin, Fintype.card_sum, hcardS, hfilt]
    omega
  have hinv3 := coneDcLevels_inv_rename_inl
    (k := ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) (ι := Fin m) g hg
    (Fintype.card {j : Fin s // 0 < nE j}) hcardτ
    ((F.map (logConeRestrict x Y e N nY nE)).map Φ'.toRingHom)
  have hinv4 := MonicSystem.inv_map_ringEquiv
    (((F.map (logConeRestrict x Y e N nY nE)).map Φ'.toRingHom).map
      (MvPowerSeries.rename (Sum.inl : Fin (Fintype.card (Fin a ⊕
          Fin (f + (Finset.univ.filter fun j => nE j = 0).card))) →
            _ ⊕ Fin (Fintype.card {j : Fin s // 0 < nE j}))).toRingHom)
    (MvPowerSeries.renameEquiv (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
      q).toRingEquiv q g
  have hinv1 := logCone_restrict_inv g hS hNg hg hpos hF
  have hinv2 : logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) ≤
      ((F.map (logConeRestrict x Y e N nY nE)).map Φ'.toRingHom).inv g :=
    iInf_le_of_le (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
      (iInf_le_of_le inferInstance (iInf_le_of_le _ (iInf_le_of_le inferInstance (iInf_le _ Φ'))))
  have hpsi : g.psi C.w = g.psi fun j => ((w j : ℚ) : ℝ) := by
    refine coneDcLevels_psi g E hw' ?_
    simp only [hcardS, Fintype.card_fin, hfilt]
    omega
  have hΦinv : ENNReal.ofReal (g.psi C.w) ≤
      (F.map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom)).inv g := by
    rw [hsys, hinv4, hinv3, hpsi, hS.lift.2.2.2.1, ← hinv1]
    exact hinv2
  have hle : ENNReal.ofReal (g.psi C.w) ≤
      ClassDD.inv (coneCompletion (logGrRedGrading x Y e N nY nE)) g := by
    rw [ClassDD.inv_eq_inv (p := ringChar (ResidueField D)) hDD g hg hdim hred hsurj hfc]
    unfold MonicSystem.inv
    refine le_iInf₂ fun c' C' => le_iInf fun h => ?_
    exact hΦinv.trans ((F.map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom)).inv_le g
      (coneStratum_admissible_of_roots
        (P := F.map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom)) (Q := fc)
        (fun i θ hθ => Polynomial.isRoot_of_mem_roots ((hroots i θ).2 hθ)) h))
  have hφY : ∀ j, φ (MvPowerSeries.X (E (Sum.inl (Sum.inl j)))) =
      algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))) := fun j => by
    have h1 : Φ.symm (MvPowerSeries.X (E (Sum.inl (Sum.inl j)))) = MvPowerSeries.X (Sum.inl j) := by
      rw [RingEquiv.symm_apply_eq]
      exact (coneDcEquiv_X α β _).symm
    show ψ (Φ.symm _) = _
    rw [h1, hψX]
    simp [logGrRedConeMap, logConeGen]
  rw [ClassDD.dIdeal_eq_of_admissible (p := ringChar (ResidueField D)) hDD g hg hdim hred hsurj hfc
    hadm hle hc hc1, logGrRedLevelIdeal, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    coneDcLevels_centre_map φ E hw' _ hφY c, coneDcLevels_range_eq, coneDcLevels_monomials_eq]

end ConeDcLevels

end LargeCharacteristic.Mixed

end
