import Together.Embedded.Fitting.Minors

namespace Together.Embedded

open Matrix

variable {A B N : Type*} [CommRing A] [CommRing B] [AddCommGroup N] [Module B N]

def syzygies {m : Type*} [Fintype m] (g : m → A) : Submodule A (m → A) :=
  LinearMap.ker (Fintype.linearCombination A g)

theorem mem_syzygies {m : Type*} [Fintype m] (g : m → A) (v : m → A) :
    v ∈ syzygies g ↔ ∑ i, v i * g i = 0 := by
  simp [syzygies, Fintype.linearCombination_apply]

theorem minorsIdeal_anti {m n : Type*} (M : Matrix m n A) {k l : ℕ} (hkl : k ≤ l) :
    minorsIdeal M l ≤ minorsIdeal M k := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    refine le_trans ?_ ih
    rw [minorsIdeal, Ideal.span_le]
    rintro _ ⟨r, c, rfl⟩
    rw [det_succ_row_zero]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
    rw [submatrix_submatrix]
    exact det_submatrix_mem_minorsIdeal M _ _

theorem syzygies_isLocalization (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    {m ι : Type*} [Fintype m] (g : m → A) (Λ : Matrix m ι A)
    (h : Submodule.span A (Set.range Λᵀ) = syzygies g) :
    Submodule.span B (Set.range (Λ.map (algebraMap A B))ᵀ) = syzygies (algebraMap A B ∘ g) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    have hq : Λᵀ q ∈ syzygies g := h ▸ Submodule.subset_span ⟨q, rfl⟩
    rw [mem_syzygies] at hq
    rw [SetLike.mem_coe, mem_syzygies]
    simp only [transpose_apply, map_apply, Function.comp_apply] at hq ⊢
    simp_rw [← map_mul, ← map_sum, hq, map_zero]
  · intro v hv
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite S v
    have hs' : ∀ i, ∃ x, algebraMap A B x = (s : A) • v i := fun i => hs i
    choose w hw using hs'
    rw [mem_syzygies] at hv
    have h0 : algebraMap A B (∑ i, w i * g i) = 0 := by
      simp only [map_sum, map_mul, hw, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum]
      simp only [Function.comp_apply] at hv
      rw [hv, mul_zero]
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff S B _).mp h0
    have hmem : (fun i => (t : A) * w i) ∈ syzygies g := by
      rw [mem_syzygies]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ht]
    rw [← h] at hmem
    have key : ∀ u ∈ Submodule.span A (Set.range Λᵀ), (fun i => algebraMap A B (u i)) ∈
        Submodule.span B (Set.range (Λ.map (algebraMap A B))ᵀ) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, rfl⟩ := hx
        exact Submodule.subset_span ⟨q, by ext i; simp⟩
      | zero =>
        convert Submodule.zero_mem _ using 1
        ext i; simp
      | add x y _ _ hx hy =>
        convert Submodule.add_mem _ hx hy using 1
        ext i; simp
      | smul a x _ hx =>
        convert Submodule.smul_mem _ (algebraMap A B a) hx using 1
        ext i; simp
    have e : (fun i => algebraMap A B ((t : A) * w i)) = algebraMap A B ((t * s : S) : A) • v := by
      ext i
      simp [map_mul, hw, Algebra.smul_def, mul_assoc]
    have hk := key _ hmem
    rw [e] at hk
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (t * s)
    rw [← hu] at hk
    have := Submodule.smul_mem _ (↑u⁻¹ : B) hk
    rwa [smul_smul, Units.inv_mul, one_smul] at this

theorem minorsIdeal_eq_top_of_span_le {m : ℕ} {ι : Type*} [Fintype ι] (g : Fin m → B)
    (Λ : Matrix (Fin m) ι B) (h : syzygies g ≤ Submodule.span B (Set.range Λᵀ))
    (T : Finset (Fin m)) (hT : Ideal.span (Set.range g) ≤ Ideal.span (g '' T)) {c : ℕ}
    (hc : T.card ≤ c) : minorsIdeal Λ (m - c) = ⊤ := by
  classical
  let U := {i : Fin m // i ∉ T}
  have hcoef : ∀ i : U, ∃ a : T → B, ∑ k, a k * g k = g i := by
    intro i
    have : g i ∈ Ideal.span (g '' T) := hT (Ideal.subset_span ⟨i, rfl⟩)
    rw [Set.image_eq_range, Ideal.mem_span_range_iff_exists_fun] at this
    exact this
  choose a ha using hcoef
  let s : U → Fin m → B := fun i => (Pi.single (i : Fin m) (1 : B) : Fin m → B) -
    ∑ k, a i k • (Pi.single (k : Fin m) (1 : B) : Fin m → B)
  have hs : ∀ i, s i ∈ Submodule.span B (Set.range Λᵀ) := by
    intro i
    apply h
    show s i ∈ LinearMap.ker _
    rw [LinearMap.mem_ker]
    simp only [s, map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single,
      smul_eq_mul, one_mul]
    rw [sub_eq_zero]
    exact (ha i).symm
  have hC : ∀ i, ∃ C : ι → B, ∑ q, C q • Λᵀ q = s i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun B).mp (hs i)
  choose C hC using hC
  let Smat : Matrix (Fin m) U B := Matrix.of fun l i => s i l
  have hSmat : Smat = Λ * Matrix.of (fun q i => C i q) := by
    ext l i
    simp only [Smat, Matrix.mul_apply, Matrix.of_apply]
    rw [← hC i]
    simp only [Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcard : m - c ≤ Fintype.card U := by
    simp only [U, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    omega
  let r : Fin (m - c) → U := fun a => (Fintype.equivFin U).symm (Fin.castLE hcard a)
  have hr : Function.Injective r :=
    (Fintype.equivFin U).symm.injective.comp (Fin.castLE_injective hcard)
  have hdet : Smat.submatrix (fun a => (r a : Fin m)) r = 1 := by
    ext a b
    have h0 : ∀ k : T, (Pi.single (k : Fin m) (1 : B) : Fin m → B) (r a : Fin m) = 0 := by
      intro k
      rw [Pi.single_apply, if_neg]
      intro hk
      apply (r a).2
      rw [hk]
      exact k.2
    rw [submatrix_apply, Matrix.one_apply]
    show s (r b) (r a) = _
    simp only [s, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero,
      Finset.sum_const_zero, sub_zero]
    rw [Pi.single_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg, if_neg hab]
      intro he
      exact hab (hr (Subtype.ext he))
  rw [eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_le, Set.singleton_subset_iff]
  have h1 := det_submatrix_mem_minorsIdeal Smat (fun a => (r a : Fin m)) r
  rw [hdet, det_one, hSmat] at h1
  exact minorsIdeal_mul_right_le Λ _ _ h1

theorem exists_erase_span_eq_of_isLocalRing [IsLocalRing B] {m c : ℕ} (g : Fin m → B)
    (f : Fin c → B) (T : Finset (Fin m)) (hT : Ideal.span (g '' T) = Ideal.span (Set.range f))
    (hcard : c < T.card) : ∃ i ∈ T, Ideal.span (g '' (T.erase i)) = Ideal.span (g '' T) := by
  classical
  set I := Ideal.span (g '' T) with hI
  have hgI : ∀ i : T, g i ∈ I := fun i => Ideal.subset_span ⟨i, i.2, rfl⟩
  have hfI : ∀ j, f j ∈ I := fun j => hT ▸ Ideal.subset_span ⟨j, rfl⟩
  have hbb : ∀ i : T, ∃ e : Fin c → B, ∑ j, e j * f j = g i := fun i =>
    (Ideal.mem_span_range_iff_exists_fun).mp (hT ▸ hgI i)
  choose bb hbb using hbb
  let k := IsLocalRing.ResidueField B
  let v : T → (Fin c → k) := fun i j => IsLocalRing.residue B (bb i j)
  have hnot : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe] at this
    omega
  obtain ⟨lam, hlam, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hlift : ∀ i : T, ∃ x : B, IsLocalRing.residue B x = lam i := fun i =>
    IsLocalRing.residue_surjective (lam i)
  choose lam' hlam' using hlift
  have hcoef : ∀ j, ∑ i, lam' i * bb i j ∈ IsLocalRing.maximalIdeal B := by
    intro j
    rw [← IsLocalRing.residue_eq_zero_iff]
    have := congrFun hlam j
    simpa [v, map_sum, map_mul, hlam', Finset.sum_apply] using this
  have hz : ∑ i, lam' i * g i ∈ IsLocalRing.maximalIdeal B * I := by
    have : ∑ i, lam' i * g i = ∑ j, (∑ i, lam' i * bb i j) * f j := by
      simp_rw [← hbb, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hcoef j) (hfI j)
  have hunit : IsUnit (lam' i0) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hlam']
    exact hi0
  set J := Ideal.span (g '' (T.erase i0)) with hJ
  have hrest : ∑ i ∈ Finset.univ.erase i0, lam' i * g i ∈ J := by
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, ?_, rfl⟩)
    have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
    exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), i.2⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => lam' i * g i) (Finset.mem_univ i0)
  have hi0mem : g i0 ∈ J ⊔ IsLocalRing.maximalIdeal B • I := by
    obtain ⟨u, hu⟩ := hunit
    have h1 : lam' i0 * g i0 ∈ J ⊔ IsLocalRing.maximalIdeal B • I := by
      have : lam' i0 * g i0 = ∑ i, lam' i * g i - ∑ i ∈ Finset.univ.erase i0, lam' i * g i := by
        rw [← hsplit]; ring
      rw [this, Ideal.smul_eq_mul]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right hz) (Ideal.mem_sup_left hrest)
    have : g i0 = ↑u⁻¹ * (lam' i0 * g i0) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ h1
  have hle : I ≤ J ⊔ IsLocalRing.maximalIdeal B • I := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    by_cases h : i = i0
    · subst h; exact hi0mem
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, Finset.mem_erase.mpr ⟨h, hi⟩, rfl⟩)
  have hfg : (I : Submodule B B).FG := ⟨(T.image g), by rw [Finset.coe_image]⟩
  have hJI : J ≤ I := Ideal.span_mono (Set.image_mono (Finset.erase_subset _ _))
  refine ⟨i0, i0.2, le_antisymm hJI ?_⟩
  exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle

theorem exists_finset_card_le_span_eq [IsLocalRing B] {m c : ℕ} (g : Fin m → B) (f : Fin c → B)
    (h : Ideal.span (Set.range g) = Ideal.span (Set.range f)) :
    ∃ T : Finset (Fin m), T.card ≤ c ∧ Ideal.span (g '' T) = Ideal.span (Set.range g) := by
  classical
  have key : ∀ n (T : Finset (Fin m)), T.card = n →
      Ideal.span (g '' T) = Ideal.span (Set.range g) →
      ∃ T' : Finset (Fin m), T'.card ≤ c ∧ Ideal.span (g '' T') = Ideal.span (Set.range g) := by
    intro n
    induction n with
    | zero => intro T hT hspan; exact ⟨T, by omega, hspan⟩
    | succ n ih =>
      intro T hT hspan
      by_cases hc : T.card ≤ c
      · exact ⟨T, hc, hspan⟩
      · obtain ⟨i, hi, he⟩ := exists_erase_span_eq_of_isLocalRing g f T (hspan.trans h) (by omega)
        exact ih (T.erase i) (by rw [Finset.card_erase_of_mem hi]; omega) (he.trans hspan)
  exact key m Finset.univ (by simp) (by simp)

theorem minorsIdeal_eq_top_of_isLocalRing [IsLocalRing B] {m c : ℕ} {ι : Type*} [Fintype ι]
    (g : Fin m → B) (Λ : Matrix (Fin m) ι B) (h : syzygies g ≤ Submodule.span B (Set.range Λᵀ))
    (f : Fin c → B) (hf : Ideal.span (Set.range g) = Ideal.span (Set.range f)) :
    minorsIdeal Λ (m - c) = ⊤ := by
  obtain ⟨T, hTc, hT⟩ := exists_finset_card_le_span_eq g f hf
  exact minorsIdeal_eq_top_of_span_le g Λ h T hT.ge hTc

theorem minorsIdeal_not_le_of_localization (p : Ideal A) [p.IsPrime] {m c : ℕ} {ι : Type*}
    [Fintype ι] (g : Fin m → A) (Λ : Matrix (Fin m) ι A)
    (h : Submodule.span A (Set.range Λᵀ) = syzygies g) (f : Fin c → Localization.AtPrime p)
    (hf : Ideal.span (Set.range (algebraMap A (Localization.AtPrime p) ∘ g)) =
      Ideal.span (Set.range f)) :
    ¬ minorsIdeal Λ (m - c) ≤ p := by
  intro hle
  have hsyz := syzygies_isLocalization (B := Localization.AtPrime p) p.primeCompl g Λ h
  have htop := minorsIdeal_eq_top_of_isLocalRing (algebraMap A _ ∘ g)
    (Λ.map (algebraMap A (Localization.AtPrime p))) hsyz.ge f hf
  rw [← minorsIdeal_map] at htop
  have hmax : (minorsIdeal Λ (m - c)).map (algebraMap A (Localization.AtPrime p)) ≤
      IsLocalRing.maximalIdeal _ := by
    rw [Ideal.map_le_iff_le_comap]
    exact hle.trans (le_of_eq (Localization.AtPrime.under_maximalIdeal (I := p)).symm)
  rw [htop] at hmax
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp hmax)

theorem minorsIdeal_not_le_of_isLocalization (p : Ideal A) [p.IsPrime] [Algebra A B]
    [IsLocalization.AtPrime B p] {m c : ℕ} {ι : Type*} [Fintype ι] (g : Fin m → A)
    (Λ : Matrix (Fin m) ι A) (h : Submodule.span A (Set.range Λᵀ) = syzygies g) (f : Fin c → B)
    (hf : Ideal.span (Set.range (algebraMap A B ∘ g)) = Ideal.span (Set.range f)) :
    ¬ minorsIdeal Λ (m - c) ≤ p := by
  haveI := IsLocalization.AtPrime.isLocalRing B p
  intro hle
  have hsyz := syzygies_isLocalization (B := B) p.primeCompl g Λ h
  have htop := minorsIdeal_eq_top_of_isLocalRing (algebraMap A B ∘ g)
    (Λ.map (algebraMap A B)) hsyz.ge f hf
  rw [← minorsIdeal_map] at htop
  have hmax : (minorsIdeal Λ (m - c)).map (algebraMap A B) ≤ IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    exact hle.trans (le_of_eq (IsLocalization.AtPrime.under_maximalIdeal B p).symm)
  rw [htop] at hmax
  exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (top_le_iff.mp hmax)

theorem exists_mem_span_eq_span_singleton_of_isLocalRing [IsLocalRing B] {s : Set B}
    (hs : s.Nonempty) {f : B} (h : Ideal.span s = Ideal.span {f}) :
    ∃ x ∈ s, Ideal.span s = Ideal.span {x} := by
  classical
  have hf : f ∈ Ideal.span s := h ▸ Ideal.subset_span rfl
  obtain ⟨T, hTs, hfT⟩ := Submodule.mem_span_finite_of_mem_span hf
  have hfT' : f ∈ Ideal.span (Set.range (fun x : T => (x : B))) := by
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hfT'
  have hu : ∀ x : T, ∃ u, u * f = x := fun x =>
    Ideal.mem_span_singleton'.mp (h ▸ Ideal.subset_span (hTs x.2))
  choose u hu using hu
  have hsum : (∑ x, c x * u x) * f = f := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hc]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, hu]
  by_cases hunit : ∃ x : T, IsUnit (c x * u x)
  · obtain ⟨x, hx⟩ := hunit
    refine ⟨x, hTs x.2, ?_⟩
    rw [h, ← hu x, Ideal.span_singleton_mul_left_unit (isUnit_of_mul_isUnit_right hx)]
  · push Not at hunit
    have hmem : (∑ x, c x * u x) ∈ IsLocalRing.maximalIdeal B :=
      Ideal.sum_mem _ fun x _ => (IsLocalRing.mem_maximalIdeal _).mpr (hunit x)
    have h1 : IsUnit (1 - ∑ x, c x * u x) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hmem
    have hf0 : f = 0 := by
      have : (1 - ∑ x, c x * u x) * f = 0 := by rw [sub_mul, one_mul, hsum, sub_self]
      exact (h1.mul_right_eq_zero).mp this
    obtain ⟨x, hx⟩ := hs
    refine ⟨x, hx, ?_⟩
    have hx0 : x = 0 := by
      have : x ∈ Ideal.span {f} := h ▸ Ideal.subset_span hx
      rwa [hf0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at this
    rw [h, hf0, hx0]

theorem minorsIdeal_eq_span_det_of_isLocalRing [IsLocalRing B] {m d : ℕ} {ι : Type*} [Nonempty ι]
    (Λ : Matrix (Fin m) ι B) (hd : d ≤ m) (f : B) (h : minorsIdeal Λ d = Ideal.span {f}) :
    ∃ ρ : Fin d → Fin m, Function.Injective ρ ∧ ∃ κ : Fin d → ι,
      minorsIdeal Λ d = Ideal.span {(Λ.submatrix ρ κ).det} := by
  classical
  have hne : {x | ∃ (r : Fin d → Fin m) (c : Fin d → ι), (Λ.submatrix r c).det = x}.Nonempty :=
    ⟨_, Fin.castLE hd, fun _ => Classical.arbitrary ι, rfl⟩
  have h' : Ideal.span {x | ∃ (r : Fin d → Fin m) (c : Fin d → ι), (Λ.submatrix r c).det = x} =
      Ideal.span {f} := h
  obtain ⟨x, ⟨r, κ, rfl⟩, hx⟩ := exists_mem_span_eq_span_singleton_of_isLocalRing hne h'
  have hx' : minorsIdeal Λ d = Ideal.span {(Λ.submatrix r κ).det} := hx
  by_cases hr : Function.Injective r
  · exact ⟨r, hr, κ, hx'⟩
  · have h0 : (Λ.submatrix r κ).det = 0 := by
      simp only [Function.Injective, not_forall] at hr
      obtain ⟨a, b, hab, hne⟩ := hr
      exact det_zero_of_row_eq hne (by ext j; simp [hab])
    have hbot : minorsIdeal Λ d = ⊥ := by
      rw [hx', h0, Ideal.span_singleton_eq_bot.mpr rfl]
    refine ⟨Fin.castLE hd, Fin.castLE_injective hd, κ, ?_⟩
    have h1 := det_submatrix_mem_minorsIdeal Λ (Fin.castLE hd) κ
    rw [hbot, Ideal.mem_bot] at h1
    rw [hbot, h1, Ideal.span_singleton_eq_bot.mpr rfl]

theorem exists_relation_of_minorsIdeal_le {m d : ℕ} {ι : Type*} (Λ : Matrix (Fin m) ι B)
    (y : Fin m → N) (hrel : ∀ q, ∑ l, Λ l q • y l = 0) (ρ : Fin d → Fin m)
    (hρ : Function.Injective ρ) (κ : Fin d → ι)
    (hμ : minorsIdeal Λ d ≤ Ideal.span {(Λ.submatrix ρ κ).det}) (a : Fin d) :
    ∃ b : Fin m → B, b (ρ a) = 1 ∧ (∀ a', a' ≠ a → b (ρ a') = 0) ∧
      (Λ.submatrix ρ κ).det • ∑ l, b l • y l = 0 := by
  classical
  set M := Λ.submatrix ρ κ with hM
  let β : Fin m → B := fun l => ∑ k, Λ l (κ k) * adjugate M k a
  have hβ0 : ∑ l, β l • y l = 0 := by
    have : ∑ k, adjugate M k a • ∑ l, Λ l (κ k) • y l = 0 := by simp [hrel]
    rw [← this]
    simp only [β, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hβρ : ∀ b0, β (ρ b0) = if b0 = a then M.det else 0 := by
    intro b0
    have := congrFun (congrFun (mul_adjugate M) b0) a
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at this
    simpa [β, M, submatrix_apply] using this
  have hβout : ∀ l, β l ∈ Ideal.span {M.det} := by
    intro l
    apply hμ
    have hc : β l = (M.updateRow a (fun k => Λ l (κ k))).det := by
      rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
      simp [β, mulVec, dotProduct, transpose_apply, mul_comm]
    rw [hc]
    have : M.updateRow a (fun k => Λ l (κ k)) = Λ.submatrix (Function.update ρ a l) κ := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [M]
      · simp [updateRow_ne hi, Function.update_of_ne hi, M]
    rw [this]
    exact det_submatrix_mem_minorsIdeal _ _ _
  choose b' hb' using fun l => Ideal.mem_span_singleton'.mp (hβout l)
  let b : Fin m → B := fun l =>
    if h : ∃ b0, ρ b0 = l then (if h.choose = a then 1 else 0) else b' l
  have hbρ : ∀ b0, b (ρ b0) = if b0 = a then 1 else 0 := by
    intro b0
    have h : ∃ b1, ρ b1 = ρ b0 := ⟨b0, rfl⟩
    simp only [b, dif_pos h]
    rw [hρ h.choose_spec]
  refine ⟨b, by rw [hbρ, if_pos rfl], fun a' ha' => by rw [hbρ, if_neg ha'], ?_⟩
  have hmul : ∀ l, M.det * b l = β l := by
    intro l
    by_cases h : ∃ b0, ρ b0 = l
    · obtain ⟨b0, rfl⟩ := h
      rw [hbρ, hβρ]
      split_ifs <;> simp
    · simp only [b, dif_neg h]
      rw [mul_comm, hb' l]
  rw [Finset.smul_sum]
  simp_rw [smul_smul, hmul]
  exact hβ0

end Together.Embedded
