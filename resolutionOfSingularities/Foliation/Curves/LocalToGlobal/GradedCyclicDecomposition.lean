import Mathlib

namespace Foliation.Curves.LocalToGlobal.GradedCyclic

open DirectSum Polynomial Module

section Basics

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup ι] [DecidableEq ι] (N : ι → Submodule K V) [Decomposition N]

noncomputable def gradedProj (χ : ι) : V →ₗ[K] V :=
  (N χ).subtype ∘ₗ (DirectSum.component K ι (fun i => ↥(N i)) χ) ∘ₗ
    (DirectSum.decomposeLinearEquiv N).toLinearMap

lemma gradedProj_apply (χ : ι) (x : V) : gradedProj N χ x = (decompose N x χ : V) := rfl

lemma gradedProj_mem (χ : ι) (x : V) : gradedProj N χ x ∈ N χ := (decompose N x χ).2

lemma gradedProj_of_mem {χ χ' : ι} {y : V} (hy : y ∈ N χ') :
    gradedProj N χ y = if χ' = χ then y else 0 := by
  rw [gradedProj_apply]
  split_ifs with h
  · subst h; exact decompose_of_mem_same N hy
  · exact decompose_of_mem_ne N hy h

lemma exists_sum_gradedProj_eq (x : V) : ∃ s : Finset ι, ∑ χ ∈ s, gradedProj N χ x = x := by
  classical
  exact ⟨_, sum_support_decompose N x⟩

def IsHomogeneousOfDegree (δ : ι) (g : V →ₗ[K] V) : Prop := ∀ χ, ∀ x ∈ N χ, g x ∈ N (χ + δ)

lemma gradedProj_add_map_eq_map_gradedProj {δ : ι} {g : V →ₗ[K] V} (hg : IsHomogeneousOfDegree N δ g) (χ : ι) (x : V) :
    gradedProj N (χ + δ) (g x) = g (gradedProj N χ x) := by
  refine DirectSum.Decomposition.inductionOn N (motive := fun x => gradedProj N (χ + δ) (g x) = g (gradedProj N χ x))
    ?_ ?_ ?_ x
  · simp
  · intro i m
    rw [gradedProj_of_mem N (hg _ _ m.2), gradedProj_of_mem N m.2]
    by_cases h : i = χ
    · subst h; simp
    · have h' : i + δ ≠ χ + δ := fun e => h (add_right_cancel e)
      simp [h, h']
  · intro a b ha hb
    simp only [_root_.map_add, ha, hb]

lemma isHomogeneousOfDegree_pow {ξ : ι} {f : V →ₗ[K] V} (hf : IsHomogeneousOfDegree N ξ f) (n : ℕ) : IsHomogeneousOfDegree N (n • ξ) (f ^ n) := by
  induction n with
  | zero => intro χ x hx; simpa using hx
  | succ n ih =>
    intro χ x hx
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact hf _ _ (ih _ _ hx)

lemma linearForm_apply_gradedProj {δ : ι} (φ : V →ₗ[K] K) (hφ : ∀ χ', χ' ≠ δ → ∀ y ∈ N χ', φ y = 0) (y : V) :
    φ y = φ (gradedProj N δ y) := by
  refine DirectSum.Decomposition.inductionOn N (motive := fun y => φ y = φ (gradedProj N δ y)) ?_ ?_ ?_ y
  · simp
  · intro i m
    rw [gradedProj_of_mem N m.2]
    by_cases h : i = δ
    · simp [h]
    · simp [h, hφ i h _ m.2]
  · intro a b ha hb
    simp only [_root_.map_add, ha, hb]

def IsGradedSubmodule (U : Submodule K V) : Prop := ∀ x ∈ U, ∀ χ, gradedProj N χ x ∈ U

lemma linearMap_eq_zero_of_isGradedSubmodule {U : Submodule K V} (hU : IsGradedSubmodule N U) {W : Type*} [AddCommGroup W] [Module K W]
    (g : V →ₗ[K] W) (h : ∀ χ, ∀ y ∈ U, y ∈ N χ → g y = 0) : ∀ x ∈ U, g x = 0 := by
  intro x hx
  obtain ⟨s, hs⟩ := exists_sum_gradedProj_eq N x
  rw [← hs, _root_.map_sum]
  exact Finset.sum_eq_zero fun χ _ => h χ _ (hU x hx χ) (gradedProj_mem N χ x)

lemma exists_homogeneous_ne_zero_of_isGradedSubmodule {U : Submodule K V} (hU : IsGradedSubmodule N U) (h : U ≠ ⊥) :
    ∃ χ, ∃ y ∈ U, y ∈ N χ ∧ y ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [eq_bot_iff]
  intro x hx
  have := linearMap_eq_zero_of_isGradedSubmodule N hU LinearMap.id (fun χ y hy hyN => hc χ y hy hyN) x hx
  simpa using this

lemma exists_homogeneous_linearForm_separating {δ : ι} {x : V} (hx : x ∈ N δ) {S : Submodule K V} (hxS : x ∉ S) :
    ∃ φ : V →ₗ[K] K, (∀ χ', χ' ≠ δ → ∀ y ∈ N χ', φ y = 0) ∧ φ x = 1 ∧
      ∀ y, gradedProj N δ y ∈ S → φ y = 0 := by
  obtain ⟨ψ, hψx, hψS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxS inferInstance
  refine ⟨(ψ x)⁻¹ • (ψ ∘ₗ gradedProj N δ), ?_, ?_, ?_⟩
  · intro χ' h y hy
    simp [gradedProj_of_mem N hy, h]
  · simp [gradedProj_of_mem N hx, hψx]
  · intro y hy
    have h1 : ψ (gradedProj N δ y) ∈ S.map ψ := Submodule.mem_map_of_mem hy
    rw [hψS] at h1
    have h2 : ψ (gradedProj N δ y) = 0 := by simpa using h1
    simp [h2]

end Basics

section Poly

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma pow_apply_not_mem_span_lower_powers_of_dvd {T : Module.End K V} {u : V} {P : K[X]} {m : ℕ} (hm : P.natDegree = m)
    (hm1 : 0 < m) (hdvd : ∀ g : K[X], aeval T g u = 0 → P ∣ g) :
    (T ^ (m - 1)) u ∉ Submodule.span K (Set.range fun i : Fin (m - 1) => (T ^ (i : ℕ)) u) := by
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  set g : K[X] := ∑ i : Fin (m - 1), C (c i) * X ^ (i : ℕ) with hgdef
  have hg : degree g < ((m - 1 : ℕ) : WithBot ℕ) := degree_sum_fin_lt c
  have hmon : (X ^ (m - 1) - g).Monic := monic_X_pow_sub hg
  have hnd : (X ^ (m - 1) - g).natDegree ≤ m - 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_le_of_degree_le hg.le))
  have hev : aeval T (X ^ (m - 1) - g) u = 0 := by
    have : aeval T (X ^ (m - 1) - g) u = (T ^ (m - 1)) u - ∑ i : Fin (m - 1), c i • (T ^ (i : ℕ)) u := by
      simp [hgdef, _root_.map_sum, Module.algebraMap_end_apply]
    rw [this, hc, sub_self]
  have hd := hdvd _ hev
  have := natDegree_le_of_dvd hd hmon.ne_zero
  omega

lemma X_pow_dvd_of_pow_apply_eq_zero {T : Module.End K V} {u : V} {k : ℕ} (hk : (T ^ k) u = 0)
    (hk1 : (T ^ (k - 1)) u ≠ 0) (g : K[X]) (hg : aeval T g u = 0) : X ^ k ∣ g := by
  by_cases g0 : g = 0
  · simp [g0]
  obtain ⟨q', hq', hnd⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g0 0
  simp only [_root_.map_zero, sub_zero] at hq' hnd
  set r := rootMultiplicity 0 g
  by_cases hr : k ≤ r
  · rw [hq']; exact dvd_mul_of_dvd_left (pow_dvd_pow X hr) _
  · exfalso
    have hcop : IsCoprime q' (X ^ k) :=
      ((irreducible_X.coprime_iff_not_dvd).mpr hnd).symm.pow_right
    obtain ⟨s, t, hst⟩ := hcop
    have hXr : (X ^ r : K[X]) = s * g + t * X ^ r * X ^ k := by
      rw [hq']; linear_combination (-(X ^ r : K[X])) * hst
    have hr0 : (T ^ r) u = 0 := by
      have := congrArg (fun p => aeval T p u) hXr
      simp only [_root_.map_add, _root_.map_mul, aeval_X_pow, LinearMap.add_apply, Module.End.mul_apply, hg, hk,
        _root_.map_zero, add_zero] at this
      exact this
    apply hk1
    have : k - 1 = (k - 1 - r) + r := by omega
    rw [this, pow_add, Module.End.mul_apply, hr0, _root_.map_zero]

end Poly

section Blocks

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup ι] [DecidableEq ι] (N : ι → Submodule K V) (f : V →ₗ[K] V)

def HasHomogeneousCyclicBasis (U : Submodule K V) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (χ : β → ι) (v : β → V) (q : β → ℕ),
    (∀ k, v k ∈ N (χ k)) ∧ (∀ k, 0 < q k) ∧
    (∀ k, (f ^ q k) (v k) ∈ Submodule.span K (Set.range fun i : Fin (q k) => (f ^ (i : ℕ)) (v k))) ∧
    LinearIndependent K (fun p : (Σ k, Fin (q k)) => (f ^ (p.2 : ℕ)) (v p.1)) ∧
    Submodule.span K (Set.range fun p : (Σ k, Fin (q k)) => (f ^ (p.2 : ℕ)) (v p.1)) = U

lemma hasHomogeneousCyclicBasis_bot : HasHomogeneousCyclicBasis N f ⊥ := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun k => k.elim, fun k => k.elim,
    fun k => k.elim, linearIndependent_empty_type, ?_⟩
  rw [Set.range_eq_empty, Submodule.span_empty]

lemma hasHomogeneousCyclicBasis_sup {U₁ U₂ : Submodule K V} (h₁ : HasHomogeneousCyclicBasis N f U₁) (h₂ : HasHomogeneousCyclicBasis N f U₂)
    (hd : Disjoint U₁ U₂) : HasHomogeneousCyclicBasis N f (U₁ ⊔ U₂) := by
  obtain ⟨β₁, _, χ₁, v₁, q₁, hv₁, hq₁, hr₁, hl₁, hs₁⟩ := h₁
  obtain ⟨β₂, _, χ₂, v₂, q₂, hv₂, hq₂, hr₂, hl₂, hs₂⟩ := h₂
  let e : (Σ k : β₁ ⊕ β₂, Fin (Sum.elim q₁ q₂ k)) ≃ (Σ k, Fin (q₁ k)) ⊕ (Σ k, Fin (q₂ k)) :=
    Equiv.sumSigmaDistrib (fun k : β₁ ⊕ β₂ => Fin (Sum.elim q₁ q₂ k))
  have hfam : (fun p : (Σ k : β₁ ⊕ β₂, Fin (Sum.elim q₁ q₂ k)) =>
      (f ^ (p.2 : ℕ)) (Sum.elim v₁ v₂ p.1)) =
      Sum.elim (fun p : Σ k, Fin (q₁ k) => (f ^ (p.2 : ℕ)) (v₁ p.1))
        (fun p : Σ k, Fin (q₂ k) => (f ^ (p.2 : ℕ)) (v₂ p.1)) ∘ e := by
    funext p; rcases p with ⟨k | k, i⟩ <;> rfl
  refine ⟨β₁ ⊕ β₂, inferInstance, Sum.elim χ₁ χ₂, Sum.elim v₁ v₂, Sum.elim q₁ q₂, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    exacts [hv₁ k, hv₂ k]
  · rintro (k | k)
    exacts [hq₁ k, hq₂ k]
  · rintro (k | k)
    exacts [hr₁ k, hr₂ k]
  · rw [hfam, linearIndependent_equiv]
    exact hl₁.sum_type hl₂ (by rw [hs₁, hs₂]; exact hd)
  · rw [hfam, Set.range_comp, e.range_eq_univ, Set.image_univ, Set.Sum.elim_range,
      Submodule.span_union, hs₁, hs₂]

lemma hasHomogeneousCyclicBasis_span_cyclic {χ : ι} {v : V} (hv : v ∈ N χ) {q : ℕ} (hq : 0 < q)
    (hr : (f ^ q) v ∈ Submodule.span K (Set.range fun i : Fin q => (f ^ (i : ℕ)) v))
    (hl : LinearIndependent K fun i : Fin q => (f ^ (i : ℕ)) v) :
    HasHomogeneousCyclicBasis N f (Submodule.span K (Set.range fun i : Fin q => (f ^ (i : ℕ)) v)) := by
  let g : (Σ _ : Unit, Fin q) → Fin q := fun p => p.2
  have hg : Function.Injective g := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ h
    simp only [g] at h
    subst h; rfl
  have hgs : Function.Surjective g := fun i => ⟨⟨(), i⟩, rfl⟩
  refine ⟨Unit, inferInstance, fun _ => χ, fun _ => v, fun _ => q, fun _ => hv, fun _ => hq,
    fun _ => hr, hl.comp g hg, ?_⟩
  have : (Set.range fun p : (Σ _ : Unit, Fin q) => (f ^ (p.2 : ℕ)) v) =
      Set.range fun i : Fin q => (f ^ (i : ℕ)) v :=
    hgs.range_comp (fun i : Fin q => (f ^ (i : ℕ)) v)
  rw [this]

end Blocks

section Peel

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup ι] [DecidableEq ι] (N : ι → Submodule K V) [Decomposition N] (ξ : ι) (f : V →ₗ[K] V)

omit [FiniteDimensional K V] in
lemma pow_apply_mem_of_mapsTo {U : Submodule K V} (hUf : ∀ x ∈ U, f x ∈ U) (n : ℕ) {x : V} (hx : x ∈ U) :
    (f ^ n) x ∈ U := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hUf _ ih

lemma hasHomogeneousCyclicBasis_of_complement_cyclic {U : Submodule K V} (hUg : IsGradedSubmodule N U) (hUf : ∀ x ∈ U, f x ∈ U) (hf : IsHomogeneousOfDegree N ξ f)
    (IH : ∀ W : Submodule K V, finrank K W < finrank K U → IsGradedSubmodule N W → (∀ x ∈ W, f x ∈ W) →
      HasHomogeneousCyclicBasis N f W)
    {χ : ι} {v : V} (hvN : v ∈ N χ) (hvU : v ∈ U) {q : ℕ} (hq : 0 < q)
    {P : K[X]} (hPm : P.Monic) (hPd : P.natDegree = q) (hPU : ∀ w ∈ U, aeval f P w = 0)
    {δ : ι} (φ : V →ₗ[K] K) (hφ : ∀ χ', χ' ≠ δ → ∀ y ∈ N χ', φ y = 0)
    (hφv : ∀ i < q, φ ((f ^ i) v) = if i = q - 1 then 1 else 0) : HasHomogeneousCyclicBasis N f U := by

  have key : ∀ b : Fin q → K,
      (∀ i < q, φ ((f ^ i) (∑ j : Fin q, b j • (f ^ (j : ℕ)) v)) = 0) → b = 0 := by
    classical
    intro b hb
    by_contra hne
    have hS : (Finset.univ.filter fun j => b j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      exact ⟨j, by simpa using hj⟩
    set j0 := (Finset.univ.filter fun j => b j ≠ 0).max' hS with hj0
    have hj0m : b j0 ≠ 0 := by
      have := Finset.max'_mem _ hS
      simpa using this
    have hle : ∀ j, b j ≠ 0 → j ≤ j0 := fun j hj => Finset.le_max' _ j (by simpa using hj)
    have hj0q : (j0 : ℕ) < q := j0.2
    have h1 := hb (q - 1 - j0) (by omega)
    rw [_root_.map_sum, _root_.map_sum, Finset.sum_eq_single j0] at h1
    · rw [_root_.map_smul, _root_.map_smul, ← Module.End.mul_apply, ← pow_add,
        show q - 1 - (j0 : ℕ) + j0 = q - 1 by omega, hφv _ (by omega), if_pos rfl, smul_eq_mul,
        _root_.mul_one] at h1
      exact hj0m h1
    · intro j _ hj
      by_cases hbj : b j = 0
      · simp [hbj]
      · have hlt' : j < j0 := lt_of_le_of_ne (hle j hbj) hj
        have hlt : (j : ℕ) < j0 := hlt'
        rw [_root_.map_smul, _root_.map_smul, ← Module.End.mul_apply, ← pow_add, hφv _ (by omega),
          if_neg (by omega), smul_zero]
    · simp
  have hli : LinearIndependent K (fun i : Fin q => (f ^ (i : ℕ)) v) := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    have := key b (fun i _ => by rw [hb]; simp)
    intro i
    rw [this]
    rfl

  have hrel : ∀ w ∈ U, (f ^ q) w = - ∑ i ∈ Finset.range q, P.coeff i • (f ^ i) w := by
    intro w hw
    have h0 := hPU w hw
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, one_smul, hPd] at h0
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply] at h0
    exact eq_neg_of_add_eq_zero_right h0

  let Φ : V →ₗ[K] (Fin q → K) := LinearMap.pi fun i : Fin q => φ ∘ₗ (f ^ (i : ℕ))
  have hΦ : ∀ x, Φ x = 0 ↔ ∀ i < q, φ ((f ^ i) x) = 0 := by
    intro x
    constructor
    · intro h i hi
      have := congrFun h ⟨i, hi⟩
      simpa [Φ] using this
    · intro h
      funext i
      simpa [Φ] using h i i.2
  let W := U ⊓ LinearMap.ker Φ
  have memW : ∀ x, x ∈ W ↔ x ∈ U ∧ ∀ i < q, φ ((f ^ i) x) = 0 := by
    intro x
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, hΦ]
  have hWf : ∀ x ∈ W, f x ∈ W := by
    intro x hx
    rw [memW] at hx ⊢
    refine ⟨hUf x hx.1, fun i hi => ?_⟩
    rw [← Module.End.mul_apply, ← pow_succ]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · exact hx.2 _ h
    · have h' : i + 1 = q := h
      rw [h', hrel x hx.1, _root_.map_neg, _root_.map_sum]
      simp only [_root_.map_smul]
      rw [Finset.sum_eq_zero (fun j hj => by rw [hx.2 j (Finset.mem_range.mp hj), smul_zero]),
        neg_zero]
  have hWg : IsGradedSubmodule N W := by
    intro x hx χ'
    rw [memW] at hx ⊢
    refine ⟨hUg x hx.1 χ', fun i hi => ?_⟩
    rw [linearForm_apply_gradedProj N φ hφ]
    have hm : (f ^ i) (gradedProj N χ' x) ∈ N (χ' + i • ξ) := isHomogeneousOfDegree_pow N hf i _ _ (gradedProj_mem N χ' x)
    rw [gradedProj_of_mem N hm]
    split_ifs with h
    · rw [← gradedProj_add_map_eq_map_gradedProj N (isHomogeneousOfDegree_pow N hf i), h, ← linearForm_apply_gradedProj N φ hφ]
      exact hx.2 i hi
    · simp
  let C := Submodule.span K (Set.range fun i : Fin q => (f ^ (i : ℕ)) v)
  have hCU : C ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact pow_apply_mem_of_mapsTo f hUf _ hvU
  have hCW : Disjoint C W := by
    rw [Submodule.disjoint_def]
    intro x hxC hxW
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hxC
    have := key b ((memW _).mp hxW).2
    simp [this]
  have hCdim : finrank K C = q := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hWdim : finrank K U ≤ finrank K W + q := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker Φ)
    have h2 := LinearMap.finrank_range_add_finrank_ker Φ
    have h3 : finrank K (LinearMap.range Φ) ≤ q := by
      have := Submodule.finrank_le (LinearMap.range Φ)
      simpa using this
    have h4 := Submodule.finrank_le (U ⊔ LinearMap.ker Φ)
    have : finrank K W = finrank K ↥(U ⊓ LinearMap.ker Φ) := rfl
    omega
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq C W
  rw [disjoint_iff.mp hCW, finrank_bot] at h5
  have hle : C ⊔ W ≤ U := sup_le hCU inf_le_left
  have hsup : C ⊔ W = U := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [hsup] at h5
  have hlt : finrank K W < finrank K U := by omega
  have hr : (f ^ q) v ∈ C := by
    rw [hrel v hvU]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
  rw [← hsup]
  exact hasHomogeneousCyclicBasis_sup N f (hasHomogeneousCyclicBasis_span_cyclic N f hvN hq hr hli) (IH W hlt hWg hWf) hCW

end Peel

section Main

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup ι] [DecidableEq ι] (N : ι → Submodule K V) [Decomposition N] (ξ : ι) (f : V →ₗ[K] V)

omit [FiniteDimensional K V] in
lemma coe_restrict_pow_apply {T : Module.End K V} {E : Submodule K V} (hE : ∀ x ∈ E, T x ∈ E) (n : ℕ)
    (z : E) : (((T.restrict hE) ^ n) z : V) = (T ^ n) (z : V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ',
      Module.End.mul_apply]

omit [FiniteDimensional K V] in
lemma coe_aeval_restrict_apply {T : Module.End K V} {E : Submodule K V} (hE : ∀ x ∈ E, T x ∈ E)
    (p : K[X]) (z : E) : ((aeval (T.restrict hE) p) z : V) = aeval T p (z : V) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [_root_.map_add, hp, hq]
  | monomial n c =>
    simp [aeval_monomial, Module.algebraMap_end_apply, coe_restrict_pow_apply]

omit [FiniteDimensional K V] in
lemma aeval_apply_mem_of_mapsTo {U : Submodule K V} (hUf : ∀ x ∈ U, f x ∈ U) (p : K[X]) {x : V}
    (hx : x ∈ U) : aeval f p x ∈ U := by
  rw [aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (pow_apply_mem_of_mapsTo f hUf i hx)

lemma hasHomogeneousCyclicBasis_of_sup_eq {U U₁ U₂ : Submodule K V}
    (IH : ∀ W : Submodule K V, finrank K W < finrank K U → IsGradedSubmodule N W → (∀ x ∈ W, f x ∈ W) →
      HasHomogeneousCyclicBasis N f W)
    (g₁ : IsGradedSubmodule N U₁) (g₂ : IsGradedSubmodule N U₂) (s₁ : ∀ x ∈ U₁, f x ∈ U₁) (s₂ : ∀ x ∈ U₂, f x ∈ U₂)
    (hd : Disjoint U₁ U₂) (hs : U₁ ⊔ U₂ = U) (n₁ : U₁ ≠ ⊥) (n₂ : U₂ ≠ ⊥) : HasHomogeneousCyclicBasis N f U := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  rw [disjoint_iff.mp hd, finrank_bot, hs] at h
  have p₁ : 0 < finrank K U₁ := Nat.pos_of_ne_zero fun h0 => n₁ (Submodule.finrank_eq_zero.mp h0)
  have p₂ : 0 < finrank K U₂ := Nat.pos_of_ne_zero fun h0 => n₂ (Submodule.finrank_eq_zero.mp h0)
  rw [← hs]
  exact hasHomogeneousCyclicBasis_sup N f (IH U₁ (by omega) g₁ s₁) (IH U₂ (by omega) g₂ s₂) hd

lemma hasHomogeneousCyclicBasis_of_isNilpotent_restrict {U : Submodule K V} (hUg : IsGradedSubmodule N U) (hUf : ∀ x ∈ U, f x ∈ U) (hf : IsHomogeneousOfDegree N ξ f)
    (IH : ∀ W : Submodule K V, finrank K W < finrank K U → IsGradedSubmodule N W → (∀ x ∈ W, f x ∈ W) →
      HasHomogeneousCyclicBasis N f W)
    (hU0 : U ≠ ⊥) (hnil : ∃ k, ∀ x ∈ U, (f ^ k) x = 0) : HasHomogeneousCyclicBasis N f U := by
  classical
  set k := Nat.find hnil with hkdef
  have hk : ∀ x ∈ U, (f ^ k) x = 0 := Nat.find_spec hnil
  have hk0 : k ≠ 0 := by
    intro h0
    apply hU0
    rw [eq_bot_iff]
    intro x hx
    have := hk x hx
    rw [h0, pow_zero, Module.End.one_apply] at this
    simp [this]
  have hk1 : ¬ ∀ x ∈ U, (f ^ (k - 1)) x = 0 := Nat.find_min hnil (by omega)
  obtain ⟨χ, v, hvU, hvN, hv⟩ : ∃ χ, ∃ v ∈ U, v ∈ N χ ∧ (f ^ (k - 1)) v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hk1 (linearMap_eq_zero_of_isGradedSubmodule N hUg (f ^ (k - 1)) hc)
  have hdvd := X_pow_dvd_of_pow_apply_eq_zero (hk v hvU) hv
  have hnm := pow_apply_not_mem_span_lower_powers_of_dvd (natDegree_X_pow (R := K) k) (Nat.pos_of_ne_zero hk0) hdvd
  have hxδ : (f ^ (k - 1)) v ∈ N (χ + (k - 1) • ξ) := isHomogeneousOfDegree_pow N hf (k - 1) χ v hvN
  obtain ⟨φ, hφ, hφx, hφS⟩ := exists_homogeneous_linearForm_separating N hxδ hnm
  refine hasHomogeneousCyclicBasis_of_complement_cyclic N ξ f hUg hUf hf IH hvN hvU (Nat.pos_of_ne_zero hk0) (monic_X_pow k)
    (natDegree_X_pow k) ?_ φ hφ ?_
  · intro w hw
    simpa using hk w hw
  · intro i hi
    split_ifs with h
    · rw [h]; exact hφx
    · apply hφS
      have him : (f ^ i) v ∈ N (χ + i • ξ) := isHomogeneousOfDegree_pow N hf i χ v hvN
      rw [gradedProj_of_mem N him]
      split_ifs
      · exact Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
      · exact Submodule.zero_mem _

noncomputable def gradedPartSupportedOn (U : Submodule K V) (Q : ι → Prop) : Submodule K V :=
  U ⊓ ⨅ (χ : ι) (_ : ¬ Q χ), LinearMap.ker (gradedProj N χ)

omit [FiniteDimensional K V] in
lemma mem_gradedPartSupportedOn {U : Submodule K V} {Q : ι → Prop} {x : V} :
    x ∈ gradedPartSupportedOn N U Q ↔ x ∈ U ∧ ∀ χ, ¬ Q χ → gradedProj N χ x = 0 := by
  simp [gradedPartSupportedOn, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

omit [FiniteDimensional K V] in
lemma isGradedSubmodule_gradedPartSupportedOn {U : Submodule K V} (hUg : IsGradedSubmodule N U) (Q : ι → Prop) : IsGradedSubmodule N (gradedPartSupportedOn N U Q) := by
  intro x hx χ'
  rw [mem_gradedPartSupportedOn] at hx ⊢
  refine ⟨hUg x hx.1 χ', fun χ hχ => ?_⟩
  rw [gradedProj_of_mem N (gradedProj_mem N χ' x)]
  split_ifs with h
  · subst h; exact hx.2 _ hχ
  · rfl

omit [FiniteDimensional K V] in
lemma gradedProj_map_of_isHomogeneousOfDegree (hf : IsHomogeneousOfDegree N ξ f) (χ : ι) (x : V) : gradedProj N χ (f x) = f (gradedProj N (χ - ξ) x) := by
  have := gradedProj_add_map_eq_map_gradedProj N hf (χ - ξ) x
  rwa [sub_add_cancel] at this

omit [FiniteDimensional K V] in
lemma mapsTo_gradedPartSupportedOn {U : Submodule K V} (hUf : ∀ x ∈ U, f x ∈ U) (hf : IsHomogeneousOfDegree N ξ f) (Q : ι → Prop)
    (hQ : ∀ χ, Q (χ - ξ) ↔ Q χ) : ∀ x ∈ gradedPartSupportedOn N U Q, f x ∈ gradedPartSupportedOn N U Q := by
  intro x hx
  rw [mem_gradedPartSupportedOn] at hx ⊢
  refine ⟨hUf x hx.1, fun χ hχ => ?_⟩
  rw [gradedProj_map_of_isHomogeneousOfDegree N ξ f hf, hx.2 _ (fun h => hχ ((hQ χ).mp h)), _root_.map_zero]

omit [FiniteDimensional K V] in
lemma sum_filter_gradedProj_mem_gradedPartSupportedOn {U : Submodule K V} (hUg : IsGradedSubmodule N U) (Q : ι → Prop) [DecidablePred Q]
    (s : Finset ι) {x : V} (hx : x ∈ U) : ∑ χ ∈ s.filter Q, gradedProj N χ x ∈ gradedPartSupportedOn N U Q := by
  rw [mem_gradedPartSupportedOn]
  refine ⟨Submodule.sum_mem _ fun χ _ => hUg x hx χ, fun χ'' hχ'' => ?_⟩
  rw [_root_.map_sum]
  refine Finset.sum_eq_zero fun χ hχ => ?_
  rw [gradedProj_of_mem N (gradedProj_mem N χ x), if_neg]
  rintro rfl
  exact hχ'' (Finset.mem_filter.mp hχ).2

omit [FiniteDimensional K V] in
lemma disjoint_gradedPartSupportedOn_compl (U : Submodule K V) (Q : ι → Prop) :
    Disjoint (gradedPartSupportedOn N U Q) (gradedPartSupportedOn N U fun χ => ¬ Q χ) := by
  rw [Submodule.disjoint_def]
  intro x h1 h2
  rw [mem_gradedPartSupportedOn] at h1 h2
  obtain ⟨s, hs⟩ := exists_sum_gradedProj_eq N x
  rw [← hs]
  refine Finset.sum_eq_zero fun χ _ => ?_
  by_cases h : Q χ
  · exact h2.2 χ (not_not.mpr h)
  · exact h1.2 χ h

omit [FiniteDimensional K V] in
lemma gradedPartSupportedOn_sup_compl {U : Submodule K V} (hUg : IsGradedSubmodule N U) (Q : ι → Prop) :
    gradedPartSupportedOn N U Q ⊔ gradedPartSupportedOn N U (fun χ => ¬ Q χ) = U := by
  classical
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro x hx
  obtain ⟨s, hs⟩ := exists_sum_gradedProj_eq N x
  rw [← hs, ← Finset.sum_filter_add_sum_filter_not s Q]
  exact Submodule.add_mem_sup (sum_filter_gradedProj_mem_gradedPartSupportedOn N hUg Q s hx)
    (sum_filter_gradedProj_mem_gradedPartSupportedOn N hUg (fun χ => ¬ Q χ) s hx)

end Main

section Inj

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup ι] [DecidableEq ι] (N : ι → Submodule K V) [Decomposition N] (ξ : ι) (f : V →ₗ[K] V)

lemma hasHomogeneousCyclicBasis_of_injective_restrict {U : Submodule K V} (hUg : IsGradedSubmodule N U) (hUf : ∀ x ∈ U, f x ∈ U) (hf : IsHomogeneousOfDegree N ξ f)
    (IH : ∀ W : Submodule K V, finrank K W < finrank K U → IsGradedSubmodule N W → (∀ x ∈ W, f x ∈ W) →
      HasHomogeneousCyclicBasis N f W)
    (hU0 : U ≠ ⊥) (hinj : ∀ x ∈ U, f x = 0 → x = 0) : HasHomogeneousCyclicBasis N f U := by
  classical
  have injPow : ∀ t : ℕ, ∀ x ∈ U, (f ^ t) x = 0 → x = 0 := by
    intro t
    induction t with
    | zero => intro x _ h; simpa using h
    | succ t ih =>
      intro x hx h
      rw [pow_succ, Module.End.mul_apply] at h
      exact hinj x hx (ih _ (hUf x hx) h)
  obtain ⟨χ0, u0, hu0U, hu0N, hu0⟩ := exists_homogeneous_ne_zero_of_isGradedSubmodule N hUg hU0

  have hd : 0 < addOrderOf ξ := by
    by_contra h0
    have h0' : addOrderOf ξ = 0 := by omega
    have hinjn : Function.Injective fun n : ℕ => n • ξ :=
      injective_nsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp h0')
    have hind : iSupIndep (fun n : ℕ => N (χ0 + n • ξ)) :=
      (Decomposition.isInternal N).submodule_iSupIndep.comp
        (fun a b h => hinjn (add_left_cancel h))
    have hli : LinearIndependent K (fun n : ℕ => (f ^ n) u0) :=
      hind.linearIndependent _ (fun n => isHomogeneousOfDegree_pow N hf n χ0 u0 hu0N)
        (fun n h => hu0 (injPow n u0 hu0U h))
    have := (hli.comp (fun i : Fin (finrank K V + 1) => (i : ℕ)) Fin.val_injective).fintype_card_le_finrank
    simp at this
  set d := addOrderOf ξ with hddef
  have hdξ : d • ξ = 0 := addOrderOf_nsmul_eq_zero ξ

  let Sset : ι → Prop := fun χ => ∃ t : ℕ, χ + t • ξ = χ0
  have hS : ∀ χ, Sset (χ - ξ) ↔ Sset χ := by
    intro χ
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t + (d - 1), ?_⟩
      have hd1 : ξ + (d - 1) • ξ = 0 := by
        rw [← succ_nsmul', Nat.sub_add_cancel hd, hdξ]
      calc χ + (t + (d - 1)) • ξ = (χ - ξ + t • ξ) + (ξ + (d - 1) • ξ) := by
            rw [add_nsmul]; abel
        _ = χ0 := by rw [ht, hd1, add_zero]
    · rintro ⟨t, ht⟩
      exact ⟨t + 1, by rw [succ_nsmul, ← ht]; abel⟩
  have hSn : ∀ χ, (¬ Sset (χ - ξ)) ↔ ¬ Sset χ := fun χ => not_congr (hS χ)
  have hu0S : u0 ∈ gradedPartSupportedOn N U Sset := by
    rw [mem_gradedPartSupportedOn]
    refine ⟨hu0U, fun χ hχ => ?_⟩
    rw [gradedProj_of_mem N hu0N, if_neg]
    rintro rfl
    exact hχ ⟨0, by simp⟩
  have hne1 : gradedPartSupportedOn N U Sset ≠ ⊥ := by
    intro h
    rw [h] at hu0S
    exact hu0 ((Submodule.mem_bot K).mp hu0S)
  by_cases hne2 : gradedPartSupportedOn N U (fun χ => ¬ Sset χ) ≠ ⊥
  · exact hasHomogeneousCyclicBasis_of_sup_eq N f IH (isGradedSubmodule_gradedPartSupportedOn N hUg _) (isGradedSubmodule_gradedPartSupportedOn N hUg _)
      (mapsTo_gradedPartSupportedOn N ξ f hUf hf _ hS) (mapsTo_gradedPartSupportedOn N ξ f hUf hf _ hSn)
      (disjoint_gradedPartSupportedOn_compl N U Sset) (gradedPartSupportedOn_sup_compl N hUg Sset) hne1 hne2
  push Not at hne2
  have hcos : ∀ χ, ∀ y ∈ U, y ∈ N χ → y ≠ 0 → Sset χ := by
    intro χ y hyU hyN hy0
    by_contra hχ
    apply hy0
    have : y ∈ gradedPartSupportedOn N U (fun χ => ¬ Sset χ) := by
      rw [mem_gradedPartSupportedOn]
      refine ⟨hyU, fun χ' hχ' => ?_⟩
      rw [gradedProj_of_mem N hyN, if_neg]
      rintro rfl
      exact hχ' hχ
    rw [hne2] at this
    exact (Submodule.mem_bot K).mp this

  let E := U ⊓ N χ0
  have hE : ∀ x ∈ E, (f ^ d) x ∈ E := by
    intro x hx
    refine ⟨pow_apply_mem_of_mapsTo f hUf d hx.1, ?_⟩
    have := isHomogeneousOfDegree_pow N hf d χ0 x hx.2
    rwa [hdξ, add_zero] at this
  let A : Module.End K E := (f ^ d).restrict hE
  have : Nontrivial E := ⟨⟨⟨u0, hu0U, hu0N⟩, 0, fun h => hu0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨x0, hx0⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator (R := K[X])
    (M := Module.AEval' A)
  let u' : E := (Module.AEval'.of A).symm x0
  let u : V := u'
  have huU : u ∈ U := u'.2.1
  have huN : u ∈ N χ0 := u'.2.2
  have hdvdA : ∀ g : K[X], aeval (f ^ d) g u = 0 → minpoly K A ∣ g := by
    intro g hg
    have h1 : aeval A g u' = 0 := by
      apply Subtype.ext
      rw [coe_aeval_restrict_apply]
      simpa using hg
    have h2 : g • x0 = 0 := by
      have e1 : x0 = Module.AEval'.of A u' := by simp [u']
      rw [e1, ← Module.AEval.of_aeval_smul]
      simp [h1]
    have h3 : g ∈ Module.annihilator K[X] (Module.AEval' A) := by
      rw [← hx0, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact h2
    rw [← Polynomial.span_minpoly_eq_annihilator, Ideal.mem_span_singleton] at h3
    exact h3
  have hAint : IsIntegral K A := Algebra.IsIntegral.isIntegral A
  set m := (minpoly K A).natDegree with hmdef
  have hm : 0 < m := minpoly.natDegree_pos hAint
  have hnmA := pow_apply_not_mem_span_lower_powers_of_dvd (T := f ^ d) (u := u) hmdef.symm hm hdvdA
  set q := m * d with hqdef
  have hq : 0 < q := Nat.mul_pos hm hd
  have hPm : (expand K d (minpoly K A)).Monic := (minpoly.monic hAint).expand hd
  have hPd : (expand K d (minpoly K A)).natDegree = q := natDegree_expand d _
  have hPU : ∀ w ∈ U, aeval f (expand K d (minpoly K A)) w = 0 := by
    apply linearMap_eq_zero_of_isGradedSubmodule N hUg (aeval f (expand K d (minpoly K A)))
    intro χ y hyU hyN
    by_cases hy0 : y = 0
    · simp [hy0]
    obtain ⟨t, ht⟩ := hcos χ y hyU hyN hy0
    have hzE : (f ^ t) y ∈ E := by
      refine ⟨pow_apply_mem_of_mapsTo f hUf t hyU, ?_⟩
      have := isHomogeneousOfDegree_pow N hf t χ y hyN
      rwa [ht] at this
    have h1 : aeval f (expand K d (minpoly K A)) ((f ^ t) y) = 0 := by
      rw [expand_aeval]
      have := coe_aeval_restrict_apply hE (minpoly K A) ⟨_, hzE⟩
      rw [minpoly.aeval] at this
      simpa using this.symm
    have hcomm : aeval f (expand K d (minpoly K A)) ((f ^ t) y) =
        (f ^ t) (aeval f (expand K d (minpoly K A)) y) := by
      have := congrArg (aeval f) (_root_.mul_comm (expand K d (minpoly K A)) (X ^ t))
      simp only [_root_.map_mul, aeval_X_pow] at this
      rw [← Module.End.mul_apply, this, Module.End.mul_apply]
    rw [hcomm] at h1
    exact injPow t _ (aeval_apply_mem_of_mapsTo f hUf _ hyU) h1

  have hdm : d * m = d * (m - 1) + d := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  have hq1 : q - 1 = d - 1 + d * (m - 1) := by
    rw [hqdef, Nat.mul_comm m d, hdm]
    generalize d * (m - 1) = z
    omega
  have hpowsplit : ∀ b : ℕ, (f ^ (d - 1 + d * b)) u = (f ^ (d - 1)) (((f ^ d) ^ b) u) := by
    intro b
    rw [pow_add, pow_mul, Module.End.mul_apply]
  have hxδ : (f ^ (q - 1)) u ∈ N (χ0 + (q - 1) • ξ) := isHomogeneousOfDegree_pow N hf (q - 1) χ0 u huN
  let S := (Submodule.span K (Set.range fun b : Fin (m - 1) => ((f ^ d) ^ (b : ℕ)) u)).map (f ^ (d - 1))
  have hAbU : ∀ b : ℕ, ((f ^ d) ^ b) u ∈ U := by
    intro b
    rw [← pow_mul]
    exact pow_apply_mem_of_mapsTo f hUf _ huU
  have hxS : (f ^ (q - 1)) u ∉ S := by
    intro hmem
    obtain ⟨s, hs, hfs⟩ := Submodule.mem_map.mp hmem
    have hsU : s ∈ U := by
      refine (Submodule.span_le.mpr ?_) hs
      rintro _ ⟨b, rfl⟩
      exact hAbU b
    have h0 : (f ^ (d - 1)) (((f ^ d) ^ (m - 1)) u - s) = 0 := by
      rw [_root_.map_sub, ← hpowsplit, ← hq1, hfs, sub_self]
    have := injPow (d - 1) _ (Submodule.sub_mem _ (hAbU _) hsU) h0
    exact hnmA (by rw [sub_eq_zero.mp this]; exact hs)
  obtain ⟨φ, hφ, hφx, hφS⟩ := exists_homogeneous_linearForm_separating N hxδ hxS
  refine hasHomogeneousCyclicBasis_of_complement_cyclic N ξ f hUg hUf hf IH huN huU hq hPm hPd hPU φ hφ ?_
  intro i hi
  split_ifs with h
  · rw [h]; exact hφx
  apply hφS
  have him := isHomogeneousOfDegree_pow N hf i χ0 u huN
  rw [gradedProj_of_mem N him]
  split_ifs with h2
  · have hiq : i < q - 1 := by omega
    have h3 : (q - 1 - i) • ξ = 0 := by
      have e1 : i • ξ = (q - 1) • ξ := add_left_cancel h2
      have h4 : (q - 1) • ξ = (q - 1 - i) • ξ + i • ξ := by
        rw [← add_nsmul, Nat.sub_add_cancel hiq.le]
      rw [h4] at e1
      exact add_eq_right.mp e1.symm
    obtain ⟨t, ht⟩ := addOrderOf_dvd_of_nsmul_eq_zero h3
    rw [← hddef] at ht
    have ht1 : 1 ≤ t := by
      rcases t with _ | t
      · simp at ht; omega
      · omega
    have htm : t ≤ m - 1 := by
      by_contra hc
      have h5 : d * m ≤ d * t := Nat.mul_le_mul_left d (by omega)
      rw [hdm] at h5
      generalize d * (m - 1) = z at *
      generalize d * t = w at *
      omega
    have e1 : d * (m - 1 - t) + d * t = d * (m - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel htm]
    have hib : i = d - 1 + d * (m - 1 - t) := by
      generalize d * (m - 1 - t) = a at *
      generalize d * (m - 1) = z at *
      generalize d * t = w at *
      omega
    rw [hib, hpowsplit]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨m - 1 - t, by omega⟩, rfl⟩)
  · exact Submodule.zero_mem _

end Inj

section MainThm

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup ι] [DecidableEq ι] (N : ι → Submodule K V) [Decomposition N] (ξ : ι) (f : V →ₗ[K] V)

theorem hasHomogeneousCyclicBasis_of_isGradedSubmodule (hf : IsHomogeneousOfDegree N ξ f) : ∀ (n : ℕ) (U : Submodule K V), finrank K U = n → IsGradedSubmodule N U →
    (∀ x ∈ U, f x ∈ U) → HasHomogeneousCyclicBasis N f U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro U hn hUg hUf
  have IH : ∀ W : Submodule K V, finrank K W < finrank K U → IsGradedSubmodule N W → (∀ x ∈ W, f x ∈ W) →
      HasHomogeneousCyclicBasis N f W := fun W hW => IHn _ (hn ▸ hW) W rfl
  by_cases hU0 : U = ⊥
  · rw [hU0]; exact hasHomogeneousCyclicBasis_bot N f

  let g := f.restrict hUf
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow g)
  have hc := hn0 (n0 + 1) (by omega)
  set n1 := n0 + 1 with hn1
  have hgc : ∀ z : U, (((g ^ n1) z : U) : V) = (f ^ n1) (z : V) := fun z => coe_restrict_pow_apply hUf n1 z
  have hcomm : ∀ x, (f ^ n1) (f x) = f ((f ^ n1) x) := by
    intro x
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  let U₁ := U ⊓ LinearMap.ker (f ^ n1)
  let U₂ := U.map (f ^ n1)
  have hU₂U : U₂ ≤ U := by
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    exact pow_apply_mem_of_mapsTo f hUf n1 hx
  have g₁ : IsGradedSubmodule N U₁ := by
    intro x hx χ
    refine ⟨hUg x hx.1 χ, ?_⟩
    show _ ∈ LinearMap.ker (f ^ n1)
    rw [LinearMap.mem_ker, ← gradedProj_add_map_eq_map_gradedProj N (isHomogeneousOfDegree_pow N hf n1), LinearMap.mem_ker.mp hx.2, _root_.map_zero]
  have s₁ : ∀ x ∈ U₁, f x ∈ U₁ := by
    intro x hx
    refine ⟨hUf x hx.1, ?_⟩
    show _ ∈ LinearMap.ker (f ^ n1)
    rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hx.2, _root_.map_zero]
  have g₂ : IsGradedSubmodule N U₂ := by
    intro y hy χ
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have := gradedProj_add_map_eq_map_gradedProj N (isHomogeneousOfDegree_pow N hf n1) (χ - n1 • ξ) x
    rw [sub_add_cancel] at this
    rw [this]
    exact Submodule.mem_map_of_mem (hUg x hx _)
  have s₂ : ∀ x ∈ U₂, f x ∈ U₂ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [← hcomm]
    exact Submodule.mem_map_of_mem (hUf x hx)
  have hd : Disjoint U₁ U₂ := by
    rw [Submodule.disjoint_def]
    intro y hy1 hy2
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy2
    have hk : (⟨y, hy1.1⟩ : U) ∈ LinearMap.ker (g ^ n1) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      rw [hgc]
      exact LinearMap.mem_ker.mp hy1.2
    have hr : (⟨y, hy1.1⟩ : U) ∈ LinearMap.range (g ^ n1) := by
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      rw [hgc]
      exact hxy
    have := Submodule.disjoint_def.mp hc.disjoint _ hk hr
    exact congrArg Subtype.val this
  have hs : U₁ ⊔ U₂ = U := by
    apply le_antisymm (sup_le inf_le_left hU₂U)
    intro x hx
    have hmem : (⟨x, hx⟩ : U) ∈ LinearMap.ker (g ^ n1) ⊔ LinearMap.range (g ^ n1) := by
      rw [hc.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := hb
    have hx' : x = (a : V) + (((g ^ n1) c : U) : V) := by
      rw [← Submodule.coe_add, hab]
    rw [hx']
    refine Submodule.add_mem_sup ⟨a.2, ?_⟩ ?_
    · show _ ∈ LinearMap.ker (f ^ n1)
      rw [LinearMap.mem_ker, ← hgc, LinearMap.mem_ker.mp ha]; rfl
    · rw [hgc]; exact Submodule.mem_map_of_mem c.2
  by_cases h2 : U₂ = ⊥
  · refine hasHomogeneousCyclicBasis_of_isNilpotent_restrict N ξ f hUg hUf hf IH hU0 ⟨n1, fun x hx => ?_⟩
    have : (f ^ n1) x ∈ U₂ := Submodule.mem_map_of_mem hx
    rw [h2] at this
    exact (Submodule.mem_bot K).mp this
  by_cases h1 : U₁ = ⊥
  · refine hasHomogeneousCyclicBasis_of_injective_restrict N ξ f hUg hUf hf IH hU0 fun x hx hfx => ?_
    have : x ∈ U₁ := by
      refine ⟨hx, ?_⟩
      show _ ∈ LinearMap.ker (f ^ n1)
      rw [LinearMap.mem_ker, hn1, pow_succ, Module.End.mul_apply, hfx, _root_.map_zero]
    rw [h1] at this
    exact (Submodule.mem_bot K).mp this
  exact hasHomogeneousCyclicBasis_of_sup_eq N f IH g₁ g₂ s₁ s₂ hd hs h1 h2

end MainThm

end Foliation.Curves.LocalToGlobal.GradedCyclic

universe u

namespace Foliation.Curves.LocalToGlobal

def GradedCyclicDecompositionExists : Prop :=
  ∀ (K V ι : Type u) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup ι] [DecidableEq ι] (N : ι → Submodule K V), DirectSum.IsInternal N →
    ∀ (ξ : ι) (f : V →ₗ[K] V), (∀ χ, ∀ x ∈ N χ, f x ∈ N (χ + ξ)) →
    ∃ (s : ℕ) (χ : Fin s → ι) (v : Fin s → V) (q : Fin s → ℕ),
      (∀ k, v k ∈ N (χ k)) ∧ (∀ k, 0 < q k) ∧
      (∀ k, (f ^ q k) (v k) ∈ Submodule.span K (Set.range fun i : Fin (q k) => (f ^ (i : ℕ)) (v k))) ∧
      LinearIndependent K (fun p : (Σ k, Fin (q k)) => (f ^ (p.2 : ℕ)) (v p.1)) ∧
      Submodule.span K (Set.range fun p : (Σ k, Fin (q k)) => (f ^ (p.2 : ℕ)) (v p.1)) = ⊤

theorem gradedCyclicDecompositionExists : GradedCyclicDecompositionExists := by
  intro K V ι _ _ _ _ _ _ N hN ξ f hf
  let _ := hN.chooseDecomposition
  obtain ⟨β, _, χ, v, q, hv, hq, hr, hl, hs⟩ :=
    GradedCyclic.hasHomogeneousCyclicBasis_of_isGradedSubmodule N ξ f hf _ ⊤ rfl (fun x _ χ => Submodule.mem_top) (fun x _ => Submodule.mem_top)
  let e := Fintype.equivFin β
  let g : (Σ k : Fin (Fintype.card β), Fin (q (e.symm k))) ≃ Σ b, Fin (q b) :=
    Equiv.sigmaCongrLeft (β := fun b => Fin (q b)) e.symm
  refine ⟨Fintype.card β, χ ∘ e.symm, v ∘ e.symm, q ∘ e.symm, fun k => hv _, fun k => hq _,
    fun k => hr _, hl.comp g g.injective, ?_⟩
  rw [← hs]
  exact congrArg _ (g.surjective.range_comp (fun p : (Σ b, Fin (q b)) => (f ^ (p.2 : ℕ)) (v p.1)))

theorem exists_nontrivial_homogeneous_map_zmodTwo_grading : ∃ (N : ZMod 2 → Submodule ℚ (ℚ × ℚ)) (f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)),
    DirectSum.IsInternal N ∧ (∀ χ, ∀ x ∈ N χ, f x ∈ N (χ + 1)) ∧ f ≠ 0 ∧ ∀ χ, N χ ≠ ⊥ := by
  let N : ZMod 2 → Submodule ℚ (ℚ × ℚ) := fun χ =>
    if χ = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ) else LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
  have h0 : N 0 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by simp [N]
  have h1 : N 1 = LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := by simp [N]
  have hall : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  let f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := (LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)
  refine ⟨N, f, ?_, ?_, ?_, ?_⟩
  · apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_pair (i := (0 : ZMod 2)) (j := 1) (by decide) hall, h0, h1]
      exact LinearMap.disjoint_inl_inr
    · apply le_antisymm le_top
      rw [← LinearMap.sup_range_inl_inr, ← h0, ← h1]
      exact sup_le (le_iSup N 0) (le_iSup N 1)
  · intro χ x hx
    rcases hall χ with rfl | rfl
    · rw [h0] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [show (0 : ZMod 2) + 1 = 1 by decide, h1]
      exact ⟨a, by simp [f]⟩
    · rw [h1] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [show (1 : ZMod 2) + 1 = 0 by decide, h0]
      exact ⟨a, by simp [f]⟩
  · intro h
    have := congrArg (fun g => g (1, 0)) h
    simp [f] at this
  · intro χ hχ
    rcases hall χ with rfl | rfl
    · rw [h0] at hχ
      have : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := ⟨1, rfl⟩
      rw [hχ] at this
      simp at this
    · rw [h1] at hχ
      have : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := ⟨1, rfl⟩
      rw [hχ] at this
      simp at this

end Foliation.Curves.LocalToGlobal
