import Mathlib
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubfield

theorem forall_mem_closure_pow_union_range_of_subset_closure {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {ι : Type} (t : ι → K)
    (A : Subring K) (G : Set K) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (hgen : (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ A, x = a ^ p} ∪ G))
    (hG : G ⊆ Subring.closure ({x | ∃ a : K, x = a ^ p} ∪ Set.range t)) :
    ∀ x : K, x ∈ Subring.closure ({x | ∃ a : K, x = a ^ p} ∪ Set.range t) := by
  set T := Subring.closure ({x | ∃ a : K, x = a ^ p} ∪ Set.range t) with hT
  have hpow : ∀ a : K, a ^ p ∈ T := fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  have hAT : ∀ a ∈ A, a ∈ T := by
    intro a ha
    have h1 : Subring.closure ({x | ∃ a ∈ A, x = a ^ p} ∪ G) ≤ T := by
      rw [Subring.closure_le]
      rintro x (⟨b, -, rfl⟩ | hx)
      · exact hpow b
      · exact hG hx
    exact h1 (hgen ha)
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have : a / b = a * b ^ (p - 1) * (b⁻¹) ^ p := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    subst hq
    simp only [Nat.add_sub_cancel, inv_pow, pow_succ]
    field_simp
  rw [this]
  exact T.mul_mem (T.mul_mem (hAT a ha) (T.pow_mem (hAT b hb) _)) (hpow _)

section
variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

abbrev pthPowerSubfield : Subfield K := (frobenius K p).fieldRange

theorem mem_pthPowerSubfield (x : K) : x ∈ pthPowerSubfield (K := K) p ↔ ∃ a : K, a ^ p = x := by
  simp [pthPowerSubfield, RingHom.mem_fieldRange, frobenius_def]

theorem pow_mem_pthPowerSubfield (a : K) : a ^ p ∈ pthPowerSubfield (K := K) p := (mem_pthPowerSubfield p _).2 ⟨a, rfl⟩

theorem pthPowerSubfield_smul_eq_mul (l : pthPowerSubfield (K := K) p) (x : K) : l • x = (l : K) * x := rfl

def pMonomial {ι : Type} [Fintype ι] (t : ι → K) (I : ι → Fin p) : K := ∏ i, t i ^ (I i : ℕ)

theorem finrank_eq_pow_and_finite_of_isPBasis {n : ℕ} (t' : Fin n → K) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t') :
    Module.finrank (pthPowerSubfield (K := K) p) K = p ^ n ∧ Module.Finite (pthPowerSubfield (K := K) p) K := by
  have hli : LinearIndependent (pthPowerSubfield (K := K) p) (pMonomial p t') := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    have hc : ∀ J, ∃ a : K, a ^ p = (g J : K) := fun J => (mem_pthPowerSubfield p _).1 (g J).2
    choose a ha using hc
    have h0 : (0 : K) = ∑ J, (∏ i, t' i ^ (J i : ℕ)) * a J ^ p := by
      rw [← hg]; simp only [pthPowerSubfield_smul_eq_mul, pMonomial, ha, mul_comm]
    have h00 : (0 : K) = ∑ J : Fin n → Fin p, (∏ i, t' i ^ (J i : ℕ)) * (fun _ => (0 : K)) J ^ p := by
      simp [zero_pow hp.out.ne_zero]
    have := (h 0).unique h0 h00
    have haI : a I = 0 := congrFun this I
    apply Subtype.ext
    rw [← ha I, haI, zero_pow hp.out.ne_zero]; rfl
  have hsp : ⊤ ≤ Submodule.span (pthPowerSubfield (K := K) p) (Set.range (pMonomial p t')) := by
    intro x _
    obtain ⟨a, ha, -⟩ := h x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun J => ⟨a J ^ p, pow_mem_pthPowerSubfield p _⟩, ?_⟩
    rw [ha]; simp only [pthPowerSubfield_smul_eq_mul, pMonomial, mul_comm]
  let b := Module.Basis.mk hli hsp
  refine ⟨?_, Module.Finite.of_basis b⟩
  rw [Module.finrank_eq_card_basis b]
  simp

theorem top_le_span_pMonomial {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K)
    (hK : ∀ x : K, x ∈ Subring.closure ({x | ∃ a : K, x = a ^ p} ∪ Set.range t)) :
    ⊤ ≤ Submodule.span (pthPowerSubfield (K := K) p) (Set.range (pMonomial p t)) := by
  set S := Submodule.span (pthPowerSubfield (K := K) p) (Set.range (pMonomial p t)) with hS
  have hall : ∀ m : ι → ℕ, ∏ i, t i ^ m i ∈ S := by
    intro m
    have he : ∏ i, t i ^ m i = (∏ i, t i ^ (m i / p)) ^ p *
        pMonomial p t (fun i => ⟨m i % p, Nat.mod_lt _ hp.out.pos⟩) := by
      rw [pMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add, Nat.div_add_mod']
    rw [he]
    have : (∏ i, t i ^ (m i / p)) ^ p * pMonomial p t (fun i => ⟨m i % p, Nat.mod_lt _ hp.out.pos⟩) =
        (⟨_, pow_mem_pthPowerSubfield p (∏ i, t i ^ (m i / p))⟩ : pthPowerSubfield (K := K) p) • pMonomial p t (fun i => ⟨m i % p, Nat.mod_lt _ hp.out.pos⟩) := rfl
    rw [this]
    exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  set M := Submodule.span (pthPowerSubfield (K := K) p) {x | ∃ m : ι → ℕ, x = ∏ i, t i ^ m i} with hM
  have hMS : M ≤ S := Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hall m)
  have hMM : M * M ≤ M := by
    rw [hM, Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨x, ⟨m, rfl⟩, y, ⟨m', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨m + m', by simp [pow_add, Finset.prod_mul_distrib]⟩
  let MR : Subring K :=
    { carrier := M
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      mul_mem' := fun hx hy => hMM (Submodule.mul_mem_mul hx hy)
      one_mem' := Submodule.subset_span ⟨0, by simp⟩
      neg_mem' := M.neg_mem }
  have hcl : Subring.closure ({x | ∃ a : K, x = a ^ p} ∪ Set.range t) ≤ MR := by
    rw [Subring.closure_le]
    rintro x (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · have : a ^ p = (⟨_, pow_mem_pthPowerSubfield p a⟩ : pthPowerSubfield (K := K) p) • (1 : K) := by rw [pthPowerSubfield_smul_eq_mul, mul_one]
      change a ^ p ∈ M
      rw [this]
      exact M.smul_mem _ (Submodule.subset_span ⟨0, by simp⟩)
    · change t i ∈ M
      exact Submodule.subset_span ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
  intro x _
  exact hMS (hcl (hK x))

theorem isPBasis_of_forall_mem_closure {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) (n : ℕ)
    (hn : Fintype.card ι = n) (hD : ∃ t' : Fin n → K, Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t')
    (hK : ∀ x : K, x ∈ Subring.closure ({x | ∃ a : K, x = a ^ p} ∪ Set.range t)) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t := by
  obtain ⟨t', ht'⟩ := hD
  obtain ⟨hrk, hfin⟩ := finrank_eq_pow_and_finite_of_isPBasis p t' ht'
  have hsp := top_le_span_pMonomial p t hK
  have hli : LinearIndependent (pthPowerSubfield (K := K) p) (pMonomial p t) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank hsp
    rw [hrk, Fintype.card_fun, Fintype.card_fin, hn]
  intro f
  have hf : f ∈ Submodule.span (pthPowerSubfield (K := K) p) (Set.range (pMonomial p t)) := hsp trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨g, hg⟩ := hf
  have hc : ∀ J, ∃ a : K, a ^ p = (g J : K) := fun J => (mem_pthPowerSubfield p _).1 (g J).2
  choose a ha using hc
  refine ⟨a, ?_, ?_⟩
  · rw [← hg]; simp only [pthPowerSubfield_smul_eq_mul, pMonomial, ha, mul_comm]
  · intro a' ha'
    have h2 : ∑ J, (⟨a' J ^ p, pow_mem_pthPowerSubfield p _⟩ : pthPowerSubfield (K := K) p) • pMonomial p t J = f := by
      rw [ha']; simp only [pthPowerSubfield_smul_eq_mul, pMonomial, mul_comm]
    have h3 : ∑ J, ((⟨a' J ^ p, pow_mem_pthPowerSubfield p _⟩ : pthPowerSubfield (K := K) p) - g J) • pMonomial p t J = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h2, hg, sub_self]
    have h4 := (Fintype.linearIndependent_iff.1 hli) _ h3
    funext J
    have h5 : a' J ^ p = a J ^ p := by
      have h6 : a' J ^ p - (g J : K) = 0 := by simpa using congrArg Subtype.val (h4 J)
      rw [sub_eq_zero.1 h6, ha]
    exact frobenius_inj K p h5

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubfield

open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LowDegreeCoefficients

section
variable {K : Type*} [Field K] {σ : Type}

def lowDegreeCoeffsIn (A : Subring K) (N : ℕ) : Subring (MvPowerSeries σ K) where
  carrier := {F | ∀ d : σ →₀ ℕ, d.degree < N → coeff d F ∈ A}
  mul_mem' := by
    intro F G hF hG d hd
    classical
    rw [coeff_mul]
    refine Subring.sum_mem _ fun x hx => Subring.mul_mem _ (hF _ ?_) (hG _ ?_)
    · have h1 : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have h2 : d.degree = x.1.degree + x.2.degree := by rw [← h1, map_add]
      omega
    · have h1 : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have h2 : d.degree = x.1.degree + x.2.degree := by rw [← h1, map_add]
      omega
  one_mem' := by
    intro d _
    classical
    rw [coeff_one]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  add_mem' := by
    intro F G hF hG d hd
    rw [map_add]; exact A.add_mem (hF d hd) (hG d hd)
  zero_mem' := by
    intro d _
    rw [map_zero]; exact A.zero_mem
  neg_mem' := by
    intro F hF d hd
    rw [map_neg]; exact A.neg_mem (hF d hd)

theorem coeff_pow_pow_eq_coeff_C_of_degree_lt (p : ℕ) [Fact p.Prime] [CharP K p] (τ : K →+* MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (c : K) (n : ℕ) (d : σ →₀ ℕ) (hd : d.degree < p ^ n) :
    coeff d (τ (c ^ p ^ n)) = coeff d (C (c ^ p ^ n) : MvPowerSeries σ K) := by
  have : CharP (MvPowerSeries σ K) p := charP_of_injective_ringHom (C_injective (σ := σ) (R := K)) p
  have hF0 : constantCoeff (τ c - C c) = 0 := by rw [map_sub, h0, constantCoeff_C, sub_self]
  have hsplit : τ (c ^ p ^ n) = C (c ^ p ^ n) + (τ c - C c) ^ p ^ n := by
    rw [map_pow, map_pow, ← add_pow_char_pow, add_sub_cancel]
  rw [hsplit, map_add, coeff_of_lt_order (f := (τ c - C c) ^ p ^ n), add_zero]
  have h2 : ((p ^ n : ℕ) : ℕ∞) ≤ ((τ c - C c) ^ p ^ n).order := le_order_pow_of_constantCoeff_eq_zero _ hF0
  have h3 : ((d.degree : ℕ) : ℕ∞) < ((p ^ n : ℕ) : ℕ∞) := by exact_mod_cast hd
  exact lt_of_lt_of_le h3 h2

theorem subset_closure_pow_pow_of_subset_closure (p : ℕ) [Fact p.Prime] [CharP K p] (A : Subring K) (G : Set K)
    (hgen : (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ A, x = a ^ p} ∪ G)) :
    ∀ n : ℕ, (A : Set K) ⊆ Subring.closure ({x : K | ∃ a ∈ A, x = a ^ p ^ n} ∪ G) := by
  intro n
  induction n with
  | zero =>
    intro a ha
    exact Subring.subset_closure (Or.inl ⟨a, ha, by simp⟩)
  | succ n ih =>
    refine hgen.trans (Subring.closure_le.2 ?_)
    rintro x (⟨a, ha, rfl⟩ | hx)
    · have hle : Subring.closure ({x : K | ∃ a ∈ A, x = a ^ p ^ n} ∪ G) ≤
          (Subring.closure ({x : K | ∃ a ∈ A, x = a ^ p ^ (n + 1)} ∪ G)).comap (frobenius K p) := by
        refine Subring.closure_le.2 ?_
        rintro y (⟨b, hb, rfl⟩ | hy)
        · rw [SetLike.mem_coe, Subring.mem_comap, frobenius_def, ← pow_mul, ← pow_succ]
          exact Subring.subset_closure (Or.inl ⟨b, hb, rfl⟩)
        · rw [SetLike.mem_coe, Subring.mem_comap, frobenius_def]
          exact pow_mem (Subring.subset_closure (Set.mem_union_right _ hy)) _
      have := hle (ih ha)
      simpa [frobenius_def] using this
    · exact Subring.subset_closure (Or.inr hx)

theorem coeff_mem_of_subset_closure (p : ℕ) [Fact p.Prime] [CharP K p] (A : Subring K) (G : Set K)
    (hgen : (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ A, x = a ^ p} ∪ G))
    (τ : K →+* MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hG : ∀ g ∈ G, ∀ d, coeff d (τ g) ∈ A) : ∀ f ∈ A, ∀ d, coeff d (τ f) ∈ A := by
  intro f hf d
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d.degree < p ^ n := ⟨d.degree, Nat.lt_pow_self hp⟩
  have hle : Subring.closure ({x : K | ∃ a ∈ A, x = a ^ p ^ n} ∪ G) ≤ (lowDegreeCoeffsIn A (p ^ n)).comap τ := by
    refine Subring.closure_le.2 ?_
    rintro y (⟨b, hb, rfl⟩ | hy)
    · intro d' hd'
      rw [coeff_pow_pow_eq_coeff_C_of_degree_lt p τ h0 b n d' hd']
      classical
      rw [coeff_C]
      split_ifs
      · exact A.pow_mem hb _
      · exact A.zero_mem
    · intro d' _
      exact hG y hy d'
  exact hle (subset_closure_pow_pow_of_subset_closure p A G hgen n hf) d hn

def unitsWithInvIn {R : Type*} [Ring R] (B : Subring R) : Subgroup Rˣ where
  carrier := {u | (u : R) ∈ B ∧ ((u⁻¹ : Rˣ) : R) ∈ B}
  mul_mem' := by
    intro u v hu hv
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact B.mul_mem hu.1 hv.1
    · rw [mul_inv_rev, Units.val_mul]; exact B.mul_mem hv.2 hu.2
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one]; exact B.one_mem
    · rw [inv_one, Units.val_one]; exact B.one_mem
  inv_mem' := by
    intro u hu
    exact ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

theorem coeff_C_add_X_mem (A : Subring K) (y : K) (hy : y ∈ A) (j : σ) :
    ∀ d, coeff d (C y + C (1 : K) * X j : MvPowerSeries σ K) ∈ A := by
  intro d
  classical
  rw [map_add, map_one, one_mul, coeff_C, coeff_X]
  split_ifs <;> simp [hy, A.one_mem, A.zero_mem, A.add_mem]

theorem coeff_map_prod_zpow_mem {r : ℕ} (A : Subring K) (e : Fin r → Kˣ) (a : Fin r → ℤ)
    (ha : ((∏ i, e i ^ a i : Kˣ) : K) ∈ A) (v : Fin r → σ) (τ : K →+* MvPowerSeries σ K)
    (he : ∀ i, τ (e i) = C (e i : K) * (1 + C (1 : K) * X (v i))) :
    ∀ d, coeff d (τ ((∏ i, e i ^ a i : Kˣ) : K)) ∈ A := by
  classical
  set B : Subring (MvPowerSeries σ K) := (MvPowerSeries.map A.subtype).range with hB
  have hBc : ∀ F ∈ B, ∀ d, coeff d F ∈ A := by
    rintro F ⟨F', rfl⟩ d
    rw [coeff_map]; exact (coeff d F').2
  have hU : ∀ i, IsUnit (1 + X (v i) : MvPowerSeries σ A) := fun i => by
    rw [isUnit_iff_constantCoeff]; simp
  let w : Fin r → (MvPowerSeries σ K)ˣ := fun i => Units.map (MvPowerSeries.map A.subtype).toMonoidHom (hU i).unit
  have hw : ∀ i, ((w i : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 + C (1 : K) * X (v i) := fun i => by
    simp [w]
  have hwB : ∀ i, w i ∈ unitsWithInvIn B := fun i => by
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  let φ : Kˣ →* (MvPowerSeries σ K)ˣ := Units.map τ.toMonoidHom
  have hφ : ∀ i, φ (e i) = Units.map (C : K →+* MvPowerSeries σ K).toMonoidHom (e i) * w i := fun i => by
    ext1
    simp only [φ, Units.coe_map, Units.val_mul, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [he i, hw i]
  have hτ : τ ((∏ i, e i ^ a i : Kˣ) : K) =
      C ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, w i ^ a i : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) := by
    have h1 : τ ((∏ i, e i ^ a i : Kˣ) : K) = ((φ (∏ i, e i ^ a i)) : MvPowerSeries σ K) := rfl
    rw [h1, map_prod]
    simp only [map_zpow, hφ, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]
    congr 1
    rw [show (C ((∏ i, e i ^ a i : Kˣ) : K) : MvPowerSeries σ K) =
      ((Units.map (C : K →+* MvPowerSeries σ K).toMonoidHom (∏ i, e i ^ a i) : (MvPowerSeries σ K)ˣ) :
        MvPowerSeries σ K) from rfl, map_prod]
    simp only [map_zpow]
  have hmem : C ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, w i ^ a i : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) ∈ B := by
    refine B.mul_mem ⟨C ⟨_, ha⟩, by rw [map_C]; rfl⟩ ?_
    exact (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (hwB i) _ : _ ∈ unitsWithInvIn B).1
  intro d
  rw [hτ]
  exact hBc _ hmem d

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LowDegreeCoefficients
