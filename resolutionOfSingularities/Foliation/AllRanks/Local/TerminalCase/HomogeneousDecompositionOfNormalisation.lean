import Foliation.AllRanks.Local.TerminalCase.MonomialIndependenceCyclotomic

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts Slicing Polynomial

section Sum

theorem sum_inv_card_equivClass_mul_sum_eq_sum {α β : Type*} [DecidableEq α] [Field β] [CharZero β] (s : Finset α) (R : α → α → Prop)
    [DecidableRel R] (hrefl : ∀ a, R a a) (hsymm : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (g : α → β) :
    ∑ a0 ∈ s, ((s.filter (fun a => R a a0)).card : β)⁻¹ * ∑ a ∈ s.filter (fun a => R a a0), g a = ∑ a ∈ s, g a := by
  have hcls : ∀ a a0, R a a0 → s.filter (fun b => R b a0) = s.filter (fun b => R b a) := by
    intro a a0 h
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hb, h1⟩ => ⟨hb, htrans _ _ _ h1 (hsymm _ _ h)⟩, fun ⟨hb, h1⟩ => ⟨hb, htrans _ _ _ h1 h⟩⟩
  calc ∑ a0 ∈ s, ((s.filter (fun a => R a a0)).card : β)⁻¹ * ∑ a ∈ s.filter (fun a => R a a0), g a
      = ∑ a0 ∈ s, ∑ a ∈ s, (if R a a0 then ((s.filter (fun b => R b a0)).card : β)⁻¹ * g a else 0) := by
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = ∑ a ∈ s, ∑ a0 ∈ s, (if R a a0 then ((s.filter (fun b => R b a)).card : β)⁻¹ * g a else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a0 _ => ?_
        split_ifs with h
        · rw [hcls a a0 h]
        · rfl
    _ = ∑ a ∈ s, g a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have he : s.filter (fun a0 => R a a0) = s.filter (fun b => R b a) := by
          ext b; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hb, h⟩ => ⟨hb, hsymm _ _ h⟩, fun ⟨hb, h⟩ => ⟨hb, hsymm _ _ h⟩⟩
        have hne : ((s.filter (fun b => R b a)).card : β) ≠ 0 :=
          Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨a, Finset.mem_filter.2 ⟨ha, hrefl a⟩⟩)
        rw [he, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end Sum

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem n_ne_zero_of_isValidWithoutGoodOrDensity (hV : D.IsValidWithoutGoodOrDensity n ρ) (i : Fin D.numBoundary) : D.n i ≠ 0 := by
  obtain ⟨_, _, _, hM⟩ := hV.isWeakKummerData
  obtain ⟨M, hM'⟩ := Ideal.exists_maximal (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder)
  obtain ⟨hreg, nb, hnb, hb⟩ := hM M hM'
  have := isPartOfRegularSystem_apply_ne_zero nb hb i
  intro h0; apply this
  apply Subtype.ext; simp [hnb i, h0]

theorem n_pow_m_mem_K (hV : D.IsValidWithoutGoodOrDensity n ρ) (i : Fin D.numBoundary) : D.n i ^ D.rootOrder ∈ D.K := by
  rw [hV.isWeakKummerData.2.2.1 i]; exact TowerCharts.mem_K_of_mem_O hV (hV.isWeakKummerData.2.1 i)

noncomputable def multiplierVector {ζ : E} (τ : E ≃ₐ[adjoinOverBase D ζ] E) : Fin D.numBoundary → E := fun i => τ (D.n i) / D.n i

noncomputable def monomialChar (c : Fin D.numBoundary → ℤ) (v : Fin D.numBoundary → E) : E := ∏ i, v i ^ c i

open Classical in

noncomputable def multiplierVectors (D : UniformizationData k Ω E) (ζ : E) : Finset (Fin D.numBoundary → E) :=
  ((Finset.univ : Finset (Fin D.numBoundary → Fin D.rootOrder)).image (fun e i => ζ ^ (e i : ℕ))).filter
    (fun v => ∃ τ : E ≃ₐ[adjoinOverBase D ζ] E, multiplierVector τ = v)

open Classical in

noncomputable def realizingAlgEquiv (D : UniformizationData k Ω E) (ζ : E) (v : Fin D.numBoundary → E) : E ≃ₐ[adjoinOverBase D ζ] E :=
  if h : ∃ τ : E ≃ₐ[adjoinOverBase D ζ] E, multiplierVector τ = v then h.choose else 1

section Gam

variable (hV : D.IsValidWithoutGoodOrDensity n ρ) {ζ : E} (hζ : IsPrimitiveRoot ζ D.rootOrder)
include hV hζ

theorem multiplierVector_mem_and_pow_eq_one (τ : E ≃ₐ[adjoinOverBase D ζ] E) (i : Fin D.numBoundary) : multiplierVector τ i ∈ adjoinOverBase D ζ ∧ multiplierVector τ i ^ D.rootOrder = 1 :=
  multiplier_mem_adjoinOverBase_and_pow_eq_one hV.isWeakKummerData.1 hζ τ (n_ne_zero_of_isValidWithoutGoodOrDensity hV i) (n_pow_m_mem_K hV i)

theorem mem_multiplierVectors {v : Fin D.numBoundary → E} : v ∈ multiplierVectors D ζ ↔ ∃ τ : E ≃ₐ[adjoinOverBase D ζ] E, multiplierVector τ = v := by
  classical
  unfold multiplierVectors
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun ⟨τ, hτ⟩ => ⟨?_, τ, hτ⟩⟩
  haveI : NeZero D.rootOrder := ⟨hV.isWeakKummerData.1.ne'⟩
  have hex : ∀ i, ∃ j : Fin D.rootOrder, ζ ^ (j : ℕ) = v i := fun i => by
    obtain ⟨j, hj, hj'⟩ := hζ.eq_pow_of_pow_eq_one (hτ ▸ (multiplierVector_mem_and_pow_eq_one hV hζ τ i).2)
    exact ⟨⟨j, hj⟩, hj'⟩
  choose e he using hex
  exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, _root_.funext he⟩

theorem multiplierVector_realizingAlgEquiv {v : Fin D.numBoundary → E} (hv : v ∈ multiplierVectors D ζ) : multiplierVector (realizingAlgEquiv D ζ v) = v := by
  classical
  have h := (mem_multiplierVectors hV hζ).1 hv
  unfold realizingAlgEquiv
  rw [dif_pos h]
  exact h.choose_spec

theorem multiplierVector_ne_zero (τ : E ≃ₐ[adjoinOverBase D ζ] E) (i : Fin D.numBoundary) : multiplierVector τ i ≠ 0 := by
  have h := (multiplierVector_mem_and_pow_eq_one hV hζ τ i).2
  intro h0; rw [h0, zero_pow hV.isWeakKummerData.1.ne'] at h; exact zero_ne_one h

theorem algEquiv_laurentMonomial_eq_monomialChar_mul (τ : E ≃ₐ[adjoinOverBase D ζ] E) (c : Fin D.numBoundary → ℤ) : τ (laurentMonomial D.n c) = monomialChar c (multiplierVector τ) * laurentMonomial D.n c := by
  unfold laurentMonomial monomialChar multiplierVector
  rw [_root_.map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, ← mul_zpow, div_mul_cancel₀ _ (n_ne_zero_of_isValidWithoutGoodOrDensity hV i)]

theorem multiplierVector_mul (τ σ : E ≃ₐ[adjoinOverBase D ζ] E) : multiplierVector (τ * σ) = multiplierVector τ * multiplierVector σ := by
  funext i
  have hσ := algEquiv_apply_eq_self_of_mem_fixed τ (multiplierVector_mem_and_pow_eq_one hV hζ σ i).1
  show (τ * σ) (D.n i) / D.n i = τ (D.n i) / D.n i * (σ (D.n i) / D.n i)
  rw [AlgEquiv.mul_apply]
  have e : σ (D.n i) = multiplierVector σ i * D.n i := by
    show σ (D.n i) = σ (D.n i) / D.n i * D.n i
    rw [div_mul_cancel₀ _ (n_ne_zero_of_isValidWithoutGoodOrDensity hV i)]
  have h2 : τ (σ (D.n i)) = multiplierVector σ i * τ (D.n i) := by rw [e, _root_.map_mul, hσ]
  rw [h2]
  unfold multiplierVector
  ring

theorem mul_mem_multiplierVectors {v w : Fin D.numBoundary → E} (hv : v ∈ multiplierVectors D ζ) (hw : w ∈ multiplierVectors D ζ) : w * v ∈ multiplierVectors D ζ := by
  obtain ⟨τ, rfl⟩ := (mem_multiplierVectors hV hζ).1 hv
  obtain ⟨σ, rfl⟩ := (mem_multiplierVectors hV hζ).1 hw
  exact (mem_multiplierVectors hV hζ).2 ⟨σ * τ, multiplierVector_mul hV hζ σ τ⟩

theorem one_mem_multiplierVectors : (1 : Fin D.numBoundary → E) ∈ multiplierVectors D ζ := by
  refine (mem_multiplierVectors hV hζ).2 ⟨1, _root_.funext fun i => ?_⟩
  show (1 : E ≃ₐ[adjoinOverBase D ζ] E) (D.n i) / D.n i = 1
  rw [AlgEquiv.one_apply, div_self (n_ne_zero_of_isValidWithoutGoodOrDensity hV i)]

omit hV hζ in
theorem monomialChar_mul (c : Fin D.numBoundary → ℤ) (w v : Fin D.numBoundary → E) : monomialChar c (w * v) = monomialChar c w * monomialChar c v := by
  unfold monomialChar
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.mul_apply, mul_zpow]

theorem monomialChar_sub {v : Fin D.numBoundary → E} (hv : v ∈ multiplierVectors D ζ) (a b : Fin D.numBoundary → ℤ) :
    monomialChar (a - b) v = monomialChar a v / monomialChar b v := by
  obtain ⟨τ, rfl⟩ := (mem_multiplierVectors hV hζ).1 hv
  unfold monomialChar
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.sub_apply, zpow_sub₀ (multiplierVector_ne_zero hV hζ τ i)]

theorem monomialChar_pow_eq_one {v : Fin D.numBoundary → E} (hv : v ∈ multiplierVectors D ζ) (c : Fin D.numBoundary → ℤ) : monomialChar c v ^ D.rootOrder = 1 := by
  obtain ⟨τ, rfl⟩ := (mem_multiplierVectors hV hζ).1 hv
  unfold monomialChar
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, (multiplierVector_mem_and_pow_eq_one hV hζ τ i).2, one_zpow]

theorem monomialChar_ne_zero {v : Fin D.numBoundary → E} (hv : v ∈ multiplierVectors D ζ) (c : Fin D.numBoundary → ℤ) : monomialChar c v ≠ 0 := by
  intro h0; have := monomialChar_pow_eq_one hV hζ hv c; rw [h0, zero_pow hV.isWeakKummerData.1.ne'] at this; exact zero_ne_one this

open Classical in

theorem sum_monomialChar_orthogonality [CharZero k] (c : Fin D.numBoundary → ℤ) :
    ∑ v ∈ multiplierVectors D ζ, monomialChar c v = if laurentMonomial D.n c ∈ D.K then ((multiplierVectors D ζ).card : E) else 0 := by
  classical
  have hx0 := laurentMonomial_ne_zero (n_ne_zero_of_isValidWithoutGoodOrDensity hV) c
  split_ifs with hK
  · rw [← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨τ, rfl⟩ := (mem_multiplierVectors hV hζ).1 hv
    have h := algEquiv_laurentMonomial_eq_monomialChar_mul hV hζ τ c
    rw [algEquiv_apply_eq_self_of_mem_fixed τ (mem_adjoinOverBase_of_mem_base ζ hK)] at h
    have : (monomialChar c (multiplierVector τ) - 1) * laurentMonomial D.n c = 0 := by rw [sub_mul, ← h]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx0)
  · have hKz : laurentMonomial D.n c ∉ adjoinOverBase D ζ := fun h =>
      hK (mem_K_of_mem_Kn_of_mem_adjoin_rootOfUnity hV hV.isWeakKummerData.1 hζ.pow_eq_one (laurentMonomial_mem_Kn c) h)
    obtain ⟨τ, hτ⟩ : ∃ τ : E ≃ₐ[adjoinOverBase D ζ] E, τ (laurentMonomial D.n c) ≠ laurentMonomial D.n c := by
      by_contra hc; push Not at hc; exact hKz (mem_of_forall_algEquiv_fixed hV (adjoinOverBase D ζ) hc)
    have hw : multiplierVector τ ∈ multiplierVectors D ζ := (mem_multiplierVectors hV hζ).2 ⟨τ, rfl⟩
    have hψ1 : monomialChar c (multiplierVector τ) ≠ 1 := by
      intro h1; apply hτ; rw [algEquiv_laurentMonomial_eq_monomialChar_mul hV hζ τ c, h1, one_mul]
    have himg : (multiplierVectors D ζ).image (fun v => multiplierVector τ * v) = multiplierVectors D ζ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        exact mul_mem_multiplierVectors hV hζ hv hw
      · rw [Finset.card_image_of_injective]
        intro v v' h
        funext i
        have := congrFun h i
        exact mul_left_cancel₀ (multiplierVector_ne_zero hV hζ τ i) this
    have hS : ∑ v ∈ multiplierVectors D ζ, monomialChar c v = monomialChar c (multiplierVector τ) * ∑ v ∈ multiplierVectors D ζ, monomialChar c v := by
      have hinj : Set.InjOn (fun v : Fin D.numBoundary → E => multiplierVector τ * v) (multiplierVectors D ζ) := fun v _ v' _ h =>
        _root_.funext fun i => mul_left_cancel₀ (multiplierVector_ne_zero hV hζ τ i) (congrFun h i)
      conv_lhs => rw [← himg]
      rw [Finset.sum_image hinj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => monomialChar_mul c _ _
    have : (1 - monomialChar c (multiplierVector τ)) * ∑ v ∈ multiplierVectors D ζ, monomialChar c v = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hψ1))

open Classical in

theorem average_monomialChar_eq_sum_class [CharZero k] (s : Finset (Fin D.numBoundary → ℤ)) (c : (Fin D.numBoundary → ℤ) → E) (hc : ∀ a ∈ s, c a ∈ D.K)
    (a0 : Fin D.numBoundary → ℤ) :
    ((multiplierVectors D ζ).card : E)⁻¹ * ∑ v ∈ multiplierVectors D ζ, (monomialChar a0 v)⁻¹ * realizingAlgEquiv D ζ v (∑ a ∈ s, c a * laurentMonomial D.n a) =
      ∑ a ∈ s.filter (fun a => laurentMonomial D.n (a - a0) ∈ D.K), c a * laurentMonomial D.n a := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hcard : ((multiplierVectors D ζ).card : E) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, one_mem_multiplierVectors hV hζ⟩)
  have step : ∀ v ∈ multiplierVectors D ζ, (monomialChar a0 v)⁻¹ * realizingAlgEquiv D ζ v (∑ a ∈ s, c a * laurentMonomial D.n a) =
      ∑ a ∈ s, c a * laurentMonomial D.n a * monomialChar (a - a0) v := by
    intro v hv
    rw [_root_.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [_root_.map_mul, algEquiv_apply_eq_self_of_mem_fixed _ (mem_adjoinOverBase_of_mem_base ζ (hc a ha)), algEquiv_laurentMonomial_eq_monomialChar_mul hV hζ, multiplierVector_realizingAlgEquiv hV hζ hv, monomialChar_sub hV hζ hv]
    field_simp [monomialChar_ne_zero hV hζ hv a0]
  rw [Finset.sum_congr rfl step, Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, sum_monomialChar_orthogonality hV hζ]
  split_ifs
  · field_simp
  · simp

end Gam

theorem exists_homogeneous_decomposition_boundaryNormalization [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) :
    ∀ h ∈ D.boundaryNormalization, ∃ (s : Finset (Fin D.numBoundary → ℤ)) (f : (Fin D.numBoundary → ℤ) → E),
      (∀ a ∈ s, f a ∈ D.boundaryNormalization ∧ IsHomogeneousOfDegree D a (f a)) ∧ h = ∑ a ∈ s, f a := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hm : 0 < D.rootOrder := hV.isWeakKummerData.1
  have hn0 := n_ne_zero_of_isValidWithoutGoodOrDensity hV
  haveI := hV.isAlgClosed
  haveI : NeZero (D.rootOrder : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic D.rootOrder E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos D.rootOrder E hm))
  have hζ : IsPrimitiveRoot ζ D.rootOrder := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  intro h hh

  have hspan := GradedData.mem_span_laurentMonomials_of_mem_adjoin (K := D.K) (L := E) hm hn0
    (fun i => ⟨⟨D.n i ^ D.rootOrder, n_pow_m_mem_K hV i⟩, rfl⟩) (h := h) hh.2
  obtain ⟨cf, hcf⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hspan
  set s := cf.support
  set c : (Fin D.numBoundary → ℤ) → E := fun a => (cf a : E) with hcdef
  have hcK : ∀ a ∈ s, c a ∈ D.K := fun a _ => (cf a).2
  have hhs : h = ∑ a ∈ s, c a * laurentMonomial D.n a := by
    rw [← hcf, Finsupp.sum]
    rfl
  set R : (Fin D.numBoundary → ℤ) → (Fin D.numBoundary → ℤ) → Prop := fun a b => laurentMonomial D.n (a - b) ∈ D.K with hR
  have hrefl : ∀ a, R a a := fun a => by
    show laurentMonomial D.n (a - a) ∈ D.K
    rw [sub_self]; unfold laurentMonomial; simp
  have hsymm : ∀ a b, R a b → R b a := fun a b hab => by
    show laurentMonomial D.n (b - a) ∈ D.K
    have : laurentMonomial D.n (b - a) = (laurentMonomial D.n (a - b))⁻¹ := by
      rw [laurentMonomial_sub_eq_div hn0, laurentMonomial_sub_eq_div hn0, inv_div]
    rw [this]; exact D.K.inv_mem hab
  have htrans : ∀ a b c, R a b → R b c → R a c := fun a b c hab hbc => by
    show laurentMonomial D.n (a - c) ∈ D.K
    have : laurentMonomial D.n (a - c) = laurentMonomial D.n (a - b) * laurentMonomial D.n (b - c) := by
      rw [laurentMonomial_sub_eq_div hn0, laurentMonomial_sub_eq_div hn0, laurentMonomial_sub_eq_div hn0]
      field_simp [laurentMonomial_ne_zero hn0 b]
    rw [this]; exact D.K.mul_mem hab hbc
  set cls : (Fin D.numBoundary → ℤ) → Finset (Fin D.numBoundary → ℤ) := fun a0 => s.filter (fun a => R a a0) with hcls
  set Q : (Fin D.numBoundary → ℤ) → E := fun a0 => ∑ a ∈ cls a0, c a * laurentMonomial D.n a with hQ
  have hOK : ∀ z ∈ D.localRing, z ∈ D.K := fun z hz => TowerCharts.mem_K_of_mem_O hV hz
  have hintk : ∀ x : k, IsIntegral D.localRing (algebraMap k E x) := fun x => by
    rw [IsScalarTower.algebraMap_apply k D.localRing E]; exact isIntegral_algebraMap
  have hQint : ∀ a0, IsIntegral D.localRing (Q a0) := by
    intro a0
    have e := average_monomialChar_eq_sum_class hV hζ s c hcK a0
    rw [← hhs] at e
    show IsIntegral D.localRing (∑ a ∈ s.filter (fun a => laurentMonomial D.n (a - a0) ∈ D.K), c a * laurentMonomial D.n a)
    rw [← e]
    refine IsIntegral.mul ?_ (IsIntegral.sum _ fun v hv => IsIntegral.mul ?_ ?_)
    · have := hintk ((multiplierVectors D ζ).card : k)⁻¹
      simpa using this
    · have hp := monomialChar_pow_eq_one hV hζ hv a0
      have : IsIntegral k (monomialChar a0 v)⁻¹ := by
        refine ⟨X ^ D.rootOrder - 1, monic_X_pow_sub_C 1 hm.ne', ?_⟩
        simp [inv_pow, hp]
      exact this.tower_top
    · exact TowerCharts.isIntegral_algEquiv_apply hOK ((realizingAlgEquiv D ζ v).restrictScalars D.K) hh.1
  have hKKn : ∀ x ∈ D.K, x ∈ D.adjoinBoundary := fun x hx => (adjoinKummerRoots D).algebraMap_mem ⟨x, hx⟩
  have hQKn : ∀ a0, Q a0 ∈ D.adjoinBoundary := fun a0 =>
    D.adjoinBoundary.sum_mem fun a ha => D.adjoinBoundary.mul_mem (hKKn _ (hcK a (Finset.mem_filter.1 ha).1)) (laurentMonomial_mem_Kn a)
  refine ⟨s, fun a0 => ((cls a0).card : E)⁻¹ * Q a0, fun a0 ha0 => ⟨?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · have := hintk ((cls a0).card : k)⁻¹
      exact IsIntegral.mul (by simpa using this) (hQint a0)
    · exact D.adjoinBoundary.mul_mem (D.adjoinBoundary.inv_mem (D.adjoinBoundary.natCast_mem _)) (hQKn a0)
  · refine ⟨((cls a0).card : E)⁻¹ * ∑ a ∈ cls a0, c a * laurentMonomial D.n (a - a0), ?_, ?_⟩
    · refine D.K.mul_mem (D.K.inv_mem (D.K.natCast_mem _)) (D.K.sum_mem fun a ha => D.K.mul_mem
        (hcK a (Finset.mem_filter.1 ha).1) (Finset.mem_filter.1 ha).2)
    · rw [mul_assoc, Finset.sum_mul]
      show _ * ∑ a ∈ cls a0, c a * laurentMonomial D.n a = _
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [mul_assoc, laurentMonomial_sub_eq_div hn0, div_mul_cancel₀ _ (laurentMonomial_ne_zero hn0 a0)]
  · rw [hhs]
    convert (sum_inv_card_equivClass_mul_sum_eq_sum (β := E) s R hrefl hsymm htrans (fun a => c a * laurentMonomial D.n a)).symm using 1

theorem laurentMonomial_linearIndependent_over_K [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) :
    ∀ (s : Finset (Fin D.numBoundary → ℤ)) (c : (Fin D.numBoundary → ℤ) → E), (∀ a ∈ s, c a ∈ D.K) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → laurentMonomial D.n (a - b) ∉ D.K) → ∑ a ∈ s, c a * laurentMonomial D.n a = 0 → ∀ a ∈ s, c a = 0 := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hm : 0 < D.rootOrder := hV.isWeakKummerData.1
  haveI := hV.isAlgClosed
  haveI : NeZero (D.rootOrder : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic D.rootOrder E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos D.rootOrder E hm))
  have hζ : IsPrimitiveRoot ζ D.rootOrder := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  intro s c hc
  exact laurentMonomial_linearIndependent_over_adjoinOverBase hV (n_ne_zero_of_isValidWithoutGoodOrDensity hV) hζ s c (fun a ha => mem_adjoinOverBase_of_mem_base ζ (hc a ha))

end Foliation.AllRanks.Local.TerminalCase
