import LargeCharacteristic.Invariant.TayAdmissible
import LargeCharacteristic.Foundations.CompleteLocal

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

section KernelHelpers

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem riTay_kernel_flat_map {w k K : Type*} [Field k] [Field K] (j : k →+* K) :
    (MvPolynomial.map (σ := w) j).Flat := by
  let _ : Algebra k K := j.toAlgebra
  have h : Module.Flat (MvPolynomial w k) (MvPolynomial w K) :=
    Module.Flat.isBaseChange (R := k) (S := MvPolynomial w k) (M := K) (MvPolynomial w K)
      (Algebra.IsPushout.out (R := k) (S := MvPolynomial w k) (R' := K) (S' := MvPolynomial w K))
  exact h

end KernelHelpers

theorem riTay_kernel_flat_coe {w K : Type*} [Finite w] [Field K] :
    (algebraMap (MvPolynomial w K) (MvPowerSeries w K)).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  exact Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv w K).toLinearEquiv

theorem riTay_kernel_shift_bijective {w K : Type*} [CommRing K] (c : w → K) :
    Function.Bijective (MvPolynomial.aeval (R := K)
      (fun v => (MvPolynomial.X v + MvPolynomial.C (c v) : MvPolynomial w K))) := by
  let f := MvPolynomial.aeval (R := K)
      (fun v => (MvPolynomial.X v + MvPolynomial.C (c v) : MvPolynomial w K))
  let g := MvPolynomial.aeval (R := K)
      (fun v => (MvPolynomial.X v - MvPolynomial.C (c v) : MvPolynomial w K))
  have h1 : f.comp g = AlgHom.id K _ := MvPolynomial.algHom_ext fun v => by
    simp [f, g]
  have h2 : g.comp f = AlgHom.id K _ := MvPolynomial.algHom_ext fun v => by
    simp [f, g]
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun φ : MvPolynomial w K →ₐ[K] MvPolynomial w K => φ x) h2
  · exact congrArg (fun φ : MvPolynomial w K →ₐ[K] MvPolynomial w K => φ x) h1

theorem riTay_kernel_mem_span_of_forall {τ ζ K : Type*} [Fintype ζ] [Fintype τ] [Field K] {h : MvPowerSeries (ζ ⊕ τ) K}
    (hh : ∀ N : ℕ, h ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ τ) K)) ⊔
        seriesMaximalIdeal (ζ ⊕ τ) K ^ N) :
    h ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ τ) K)) := by
  classical
  set U : Set ((ζ ⊕ τ) →₀ ℕ) := {b | ∃ z, b (Sum.inl z) ≠ 0} with hUdef
  have hU : ∀ b c : (ζ ⊕ τ) →₀ ℕ, b ∈ U → b ≤ c → c ∈ U := by
    rintro b c ⟨z, hz⟩ hbc
    exact ⟨z, fun h0 => hz (Nat.eq_zero_of_le_zero (h0 ▸ hbc (Sum.inl z)))⟩
  have hJU : Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ τ) K)) ≤
      Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : K) : MvPowerSeries (ζ ⊕ τ) K)) '' U) := by
    rw [Ideal.span_le]
    rintro _ ⟨z, rfl⟩
    refine Ideal.subset_span ⟨Finsupp.single (Sum.inl z) 1, ⟨z, by simp⟩, rfl⟩
  have hUJ : Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : K) : MvPowerSeries (ζ ⊕ τ) K)) '' U) ≤
      Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ τ) K)) := by
    rw [Ideal.span_le]
    rintro _ ⟨b, ⟨z, hz⟩, rfl⟩
    have e : (MvPowerSeries.monomial b (1 : K) : MvPowerSeries (ζ ⊕ τ) K) =
        MvPowerSeries.X (Sum.inl z) * MvPowerSeries.monomial (b - Finsupp.single (Sum.inl z) 1) 1 := by
      rw [← pow_one (MvPowerSeries.X (Sum.inl z)), MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hz))]
    show (MvPowerSeries.monomial b (1 : K) : MvPowerSeries (ζ ⊕ τ) K) ∈ _
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨z, rfl⟩)
  refine hUJ ((centreIdeal_mem_span_monomial_iff hU h).2 fun b hb => ?_)
  by_contra hbU
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hh (b.degree + 1))
  have hx0 : MvPowerSeries.coeff b x = 0 := by
    by_contra hx0
    exact hbU ((centreIdeal_mem_span_monomial_iff hU x).1 (hJU hx) b hx0)
  have hy0 : MvPowerSeries.coeff b y = 0 := by
    apply MvPowerSeries.coeff_of_lt_order
    have := (le_seriesOrder_iff_mem_pow y (b.degree + 1)).2 hy
    refine lt_of_lt_of_le ?_ this
    exact_mod_cast Nat.lt_succ_self _
  apply hb
  rw [← hxy, map_add, hx0, hy0, add_zero]

theorem riTay_kernel_ringHom_ext {p : ℕ} [Fact p.Prime] {k K τ ι : Type*} [CommRing k] [CommRing K]
    [CharP K p] {b : ι → k} (hb : IsPGenerating p b) {f g : k →+* MvPowerSeries τ K}
    (hc : ∀ x, MvPowerSeries.constantCoeff (f x) = MvPowerSeries.constantCoeff (g x))
    (hfg : ∀ i, f (b i) = g (b i)) : f = g := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hC : Function.Injective (MvPowerSeries.C : K →+* MvPowerSeries τ K) := fun x y h => by
    simpa using congrArg MvPowerSeries.constantCoeff h
  have : CharP (MvPowerSeries τ K) p := charP_of_injective_ringHom hC p
  have key : ∀ n : ℕ, ∀ x, (n : ℕ∞) ≤ (f x - g x).order := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [zero_add, Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero, map_sub,
          hc, sub_self]
      · obtain ⟨a, -, rfl⟩ := hb x
        have hd : f (PBasis.combination p b a) - g (PBasis.combination p b a) =
            a.sum fun μ c => (f c - g c) ^ p * μ.prod fun i m => g (b i) ^ m := by
          unfold PBasis.combination PBasis.monomial
          simp only [Finsupp.sum, map_sum, map_mul, map_pow, Finsupp.prod, map_prod, hfg]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [sub_pow_char, sub_mul]
        rw [hd]
        apply MvPowerSeries.le_order
        intro d hd'
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_eq_zero fun μ _ => ?_
        apply MvPowerSeries.coeff_of_lt_order
        refine lt_of_lt_of_le hd' (le_trans ?_ MvPowerSeries.le_order_mul)
        refine le_trans ?_ le_self_add
        refine le_trans ?_ (MvPowerSeries.le_order_pow _)
        have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ((p * n : ℕ) : ℕ∞) := by
          exact_mod_cast (by nlinarith : n + 1 ≤ p * n)
        refine le_trans h1 ?_
        rw [Nat.cast_mul, ← nsmul_eq_mul]
        gcongr
        exact ih _
  ext1 x
  rw [← sub_eq_zero, ← MvPowerSeries.order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  exact fun m => key m x

theorem riTay_kernel_exists_sub_mem {τ K R : Type*} [Fintype τ] [Field K] [CommRing R]
    (io : R →+* MvPowerSeries τ K) (J : Ideal (MvPowerSeries τ K))
    (hres : ∀ c : K, ∃ a, MvPowerSeries.C c - io a ∈ seriesMaximalIdeal τ K)
    (hvar : ∀ t, MvPowerSeries.X t ∈ J ∨
      ∃ a, MvPowerSeries.X t - io a ∈ seriesMaximalIdeal τ K ^ 2)
    (L : ℕ) (g : MvPowerSeries τ K) : ∃ a, g - io a ∈ J ⊔ seriesMaximalIdeal τ K ^ L := by
  classical
  set m := seriesMaximalIdeal τ K with hm
  set I := J ⊔ m ^ L with hI
  let Q : Subring (MvPowerSeries τ K) :=
    ((Ideal.Quotient.mk I).comp io).range.comap (Ideal.Quotient.mk I)
  have hQ : ∀ x, x ∈ Q ↔ ∃ a, x - io a ∈ I := by
    intro x
    simp only [Q, Subring.mem_comap, RingHom.mem_range, RingHom.comp_apply]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, Ideal.Quotient.eq.1 ha.symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, (Ideal.Quotient.eq.2 ha).symm⟩
  have hIQ : ∀ x ∈ I, x ∈ Q := fun x hx => (hQ x).2 ⟨0, by simpa using hx⟩
  have hioQ : ∀ a, io a ∈ Q := fun a => (hQ _).2 ⟨a, by simp⟩
  have hres' : ∀ t, ∃ q ∈ Q, t - q ∈ m := by
    intro t
    obtain ⟨a, ha⟩ := hres (MvPowerSeries.constantCoeff t)
    refine ⟨io a, hioQ a, ?_⟩
    have h1 : t - MvPowerSeries.C (MvPowerSeries.constantCoeff t) ∈ m :=
      mem_seriesMaximalIdeal.2 (by simp)
    have := m.add_mem h1 ha
    rwa [sub_add_sub_cancel] at this
  have hm2 : m ^ 2 ≤ m := Ideal.pow_le_self two_ne_zero
  have hmul : ∀ a b c : ℕ, c ≤ a + b → ∀ x y, x ∈ m ^ a → y ∈ m ^ b → x * y ∈ m ^ c :=
    fun a b c h x y hx hy => Ideal.pow_le_pow_right h (by rw [pow_add]; exact Ideal.mul_mem_mul hx hy)
  have hG : ∀ x ∈ m, ∃ q ∈ Q, q ∈ m ∧ x - q ∈ m ^ 2 := by
    intro x hx
    have hx' := riTay_seriesMaximalIdeal_le_span (σ := τ) (k := K) hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      rcases hvar t with ht | ⟨a, ha⟩
      · exact ⟨MvPowerSeries.X t, hIQ _ (Ideal.mem_sup_left ht), X_mem_seriesMaximalIdeal t,
          by simp⟩
      · refine ⟨io a, hioQ a, ?_, ha⟩
        have := m.sub_mem (X_mem_seriesMaximalIdeal t) (hm2 ha)
        rwa [sub_sub_cancel] at this
    | zero => exact ⟨0, Q.zero_mem, m.zero_mem, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨q, hq, hqm, hyq⟩ := hy
      obtain ⟨q', hq', hqm', hzq⟩ := hz
      refine ⟨q + q', Q.add_mem hq hq', m.add_mem hqm hqm', ?_⟩
      have := (m ^ 2).add_mem hyq hzq
      convert this using 1
      ring
    | smul t y _ hy =>
      obtain ⟨q, hq, hqm, hyq⟩ := hy
      obtain ⟨q', hq', htq⟩ := hres' t
      refine ⟨q' * q, Q.mul_mem hq' hq, m.mul_mem_left _ hqm, ?_⟩
      have e : t • y - q' * q = q' * (y - q) + (t - q') * q + (t - q') * (y - q) := by
        rw [smul_eq_mul]
        ring
      rw [e]
      refine (m ^ 2).add_mem ((m ^ 2).add_mem ((m ^ 2).mul_mem_left _ hyq) ?_) ?_
      · exact hmul 1 1 2 le_rfl _ _ (by rwa [pow_one]) (by rwa [pow_one])
      · exact (m ^ 2).mul_mem_left _ hyq
  have hS : ∀ n, ∀ x ∈ m ^ n, ∃ q ∈ Q, q ∈ m ^ n ∧ x - q ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x _
      obtain ⟨q, hq, hxq⟩ := hres' x
      exact ⟨q, hq, by simp, by simpa using hxq⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
      · obtain ⟨q, hq, hqm, hyq⟩ := ih y hy
        obtain ⟨q', hq', hqm', hzq⟩ := hG z hz
        refine ⟨q * q', Q.mul_mem hq hq', hmul n 1 (n + 1) le_rfl _ _ hqm (by rwa [pow_one]), ?_⟩
        have e : y * z - q * q' = q * (z - q') + (y - q) * q' + (y - q) * (z - q') := by ring
        rw [e]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
        · exact hmul n 2 (n + 1 + 1) (by omega) _ _ hqm hzq
        · exact hmul (n + 1) 1 (n + 1 + 1) (by omega) _ _ hyq (by rwa [pow_one])
        · exact hmul (n + 1) 2 (n + 1 + 1) (by omega) _ _ hyq hzq
      · obtain ⟨q, hq, hqm, hyq⟩ := hy
        obtain ⟨q', hq', hqm', hzq⟩ := hz
        refine ⟨q + q', Q.add_mem hq hq', Ideal.add_mem _ hqm hqm', ?_⟩
        have := Ideal.add_mem _ hyq hzq
        convert this using 1
        ring
  have hT : ∀ n, ∀ x, ∃ q ∈ Q, x - q ∈ m ^ n := by
    intro n
    induction n with
    | zero => intro x; exact ⟨0, Q.zero_mem, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨q, hq, hxq⟩ := ih x
      obtain ⟨q', hq', -, h'⟩ := hS n _ hxq
      refine ⟨q + q', Q.add_mem hq hq', ?_⟩
      convert h' using 1
      ring
  obtain ⟨q, hq, hgq⟩ := hT L g
  have hg : g ∈ Q := by
    have := Q.add_mem hq (hIQ _ (Ideal.mem_sup_right hgq))
    rwa [add_sub_cancel] at this
  exact (hQ g).1 hg

variable {p N : ℕ} [Fact p.Prime] {ζ ι : Type*} {k : Type u} [Fintype ζ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries ζ k) ι)

theorem riTay_kernel_le_span {β σ' : Type*} {K : Type u} [Field K] [CharP K p] {j₃ : k →+* K}
    {b : β → k} {s : Set β} [Fintype s] [Fintype σ'] {e : ℕ} {B' : Fin e → K}
    {θ₃ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K} (hθ : IsTayMap p j₃ b s θ₃)
    (hB : IsPBasis p (Sum.elim (fun i : {i // i ∉ s} => j₃ (b i)) B'))
    (hgen : Subfield.closure (Set.range j₃ ∪ Set.range B') = ⊤)
    {Tr : K →+* MvPowerSeries (Fin e ⊕ σ') K}
    (hTr0 : ∀ a, MvPowerSeries.constantCoeff (Tr a) = a)
    (hTrB : ∀ i, Tr (B' i) = MvPowerSeries.C (B' i) + MvPowerSeries.X (Sum.inl i))
    (hTrb : ∀ i : {i // i ∉ s}, Tr (j₃ (b i)) = MvPowerSeries.C (j₃ (b i)))
    {π : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K →+* MvPowerSeries (Fin e ⊕ σ') K}
    (hπC : ∀ a, π (MvPowerSeries.C a) = Tr a)
    (hπz : ∀ z, π (MvPowerSeries.X (Sum.inl z)) = 0)
    (hπu : ∀ i : s, π (MvPowerSeries.X (Sum.inr (Sum.inl i))) =
      MvPowerSeries.C (j₃ (b i)) - Tr (j₃ (b i)))
    (hπs : ∀ x : σ', π (MvPowerSeries.X (Sum.inr (Sum.inr x))) = MvPowerSeries.X (Sum.inr x))
    (hπm : ∀ n : ℕ, (seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ n).map π ≤
      seriesMaximalIdeal (Fin e ⊕ σ') K ^ n)
    {h : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K} (hh : π h = 0) :
    h ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K)) := by
  classical
  obtain ⟨Tt, hTt, hθC⟩ := hθ.exists_taylor
  have hθb_mem : ∀ i : s, θ₃ (MvPowerSeries.C (b i)) =
      MvPowerSeries.C (j₃ (b i)) + MvPowerSeries.X (Sum.inr (Sum.inl i)) := by
    intro i
    rw [hθC, hTt.apply_of_mem i.1 i.2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hθb_not : ∀ i ∉ s, θ₃ (MvPowerSeries.C (b i)) = MvPowerSeries.C (j₃ (b i)) := by
    intro i hi
    rw [hθC, hTt.apply_of_not_mem i hi, MvPowerSeries.map_C]
  have hπcc : ∀ g, MvPowerSeries.constantCoeff (π g) = MvPowerSeries.constantCoeff g := by
    intro g
    have h1 : g - MvPowerSeries.C (MvPowerSeries.constantCoeff g) ∈
        seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ 1 := by
      rw [pow_one]
      exact mem_seriesMaximalIdeal.2 (by simp)
    have h2 := hπm 1 (Ideal.mem_map_of_mem π h1)
    rw [pow_one] at h2
    have h3 := mem_seriesMaximalIdeal.1 h2
    rw [map_sub, hπC, map_sub, hTr0, sub_eq_zero] at h3
    exact h3
  have hπθ : π.comp (θ₃.comp MvPowerSeries.C) = MvPowerSeries.C.comp j₃ := by
    refine riTay_kernel_ringHom_ext (p := p) hθ.isPBasis.isPGenerating (fun x => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply]
      rw [hπcc, riTay_constantCoeff_map hθ, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_C]
    · simp only [RingHom.comp_apply]
      by_cases hi : i ∈ s
      · rw [hθb_mem ⟨i, hi⟩, map_add, hπC, hπu ⟨i, hi⟩]
        exact add_sub_cancel _ _
      · rw [hθb_not i hi, hπC, hTrb ⟨i, hi⟩]
  set c : Fin e ⊕ σ' → K := Sum.elim B' 0 with hc
  set ε : MvPolynomial (Fin e ⊕ σ') k →+* K := MvPolynomial.eval₂Hom j₃ c with hε
  set P : Ideal (MvPolynomial (Fin e ⊕ σ') k) := RingHom.ker ε with hPdef
  have hP : P.IsPrime := RingHom.ker_isPrime ε
  set sh : MvPolynomial (Fin e ⊕ σ') K →ₐ[K] MvPolynomial (Fin e ⊕ σ') K :=
    MvPolynomial.aeval fun v => MvPolynomial.X v + MvPolynomial.C (c v) with hsh
  set ψ₀ : MvPolynomial (Fin e ⊕ σ') k →+* MvPowerSeries (Fin e ⊕ σ') K :=
    (algebraMap (MvPolynomial (Fin e ⊕ σ') K) (MvPowerSeries (Fin e ⊕ σ') K)).comp
      ((sh : MvPolynomial (Fin e ⊕ σ') K →+* MvPolynomial (Fin e ⊕ σ') K).comp
        (MvPolynomial.map j₃)) with hψ₀
  have hcoe : ∀ q : MvPolynomial (Fin e ⊕ σ') K,
      algebraMap (MvPolynomial (Fin e ⊕ σ') K) (MvPowerSeries (Fin e ⊕ σ') K) q = q := by
    intro q
    rw [MvPowerSeries.algebraMap_apply']
    ext d
    simp
  have hψ₀C : ∀ a, ψ₀ (MvPolynomial.C a) = MvPowerSeries.C (j₃ a) := by
    intro a
    simp [ψ₀, sh, hcoe]
  have hψ₀X : ∀ v, ψ₀ (MvPolynomial.X v) = MvPowerSeries.X v + MvPowerSeries.C (c v) := by
    intro v
    simp [ψ₀, sh, hcoe]
  have hψ₀cc : ∀ f, MvPowerSeries.constantCoeff (ψ₀ f) = ε f := by
    intro f
    have : (MvPowerSeries.constantCoeff : MvPowerSeries (Fin e ⊕ σ') K →+* K).comp ψ₀ = ε := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
      · simp [hψ₀C, ε]
      · simp [hψ₀X, ε]
    exact RingHom.congr_fun this f
  have hψ₀flat : ψ₀.Flat :=
    RingHom.Flat.comp (RingHom.Flat.comp (riTay_kernel_flat_map j₃)
      (RingHom.Flat.of_bijective (riTay_kernel_shift_bijective c))) riTay_kernel_flat_coe
  set io₀ : MvPolynomial (Fin e ⊕ σ') k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K :=
    MvPolynomial.eval₂Hom (θ₃.comp MvPowerSeries.C)
      (Sum.elim (fun i => MvPowerSeries.C (B' i)) (fun x => MvPowerSeries.X (Sum.inr (Sum.inr x))))
    with hio₀
  have hio₀cc : ∀ f, MvPowerSeries.constantCoeff (io₀ f) = ε f := by
    intro f
    have : (MvPowerSeries.constantCoeff : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K →+* K).comp io₀ = ε := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
      · simp [io₀, ε, riTay_constantCoeff_map hθ]
      · rcases v with v | v <;> simp [io₀, ε, c]
    exact RingHom.congr_fun this f
  have hπio₀ : π.comp io₀ = ψ₀ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · have := RingHom.congr_fun hπθ a
      simp only [RingHom.comp_apply] at this
      simp [io₀, hψ₀C, this]
    · rcases v with v | v
      · simp [io₀, hψ₀X, hπC, hTrB, c, add_comm]
      · simp [io₀, hψ₀X, hπs, c]
  have hψunit : ∀ f : P.primeCompl, IsUnit (ψ₀ f) := fun f =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [hψ₀cc]
      exact isUnit_iff_ne_zero.2 fun h0 => f.2 (RingHom.mem_ker.2 h0))
  have hiounit : ∀ f : P.primeCompl, IsUnit (io₀ f) := fun f =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [hio₀cc]
      exact isUnit_iff_ne_zero.2 fun h0 => f.2 (RingHom.mem_ker.2 h0))
  let ψ : Localization.AtPrime P →+* MvPowerSeries (Fin e ⊕ σ') K :=
    IsLocalization.lift (M := P.primeCompl) hψunit
  let io : Localization.AtPrime P →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K :=
    IsLocalization.lift (M := P.primeCompl) hiounit
  have hψalg : ∀ x, ψ (algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) x) = ψ₀ x :=
    fun x => IsLocalization.lift_eq _ _
  have hioalg : ∀ x, io (algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) x) = io₀ x :=
    fun x => IsLocalization.lift_eq _ _
  have hπio : π.comp io = ψ := by
    refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, hψalg, hioalg]
    rw [← hπio₀, RingHom.comp_apply]
  have hπio' : ∀ a, π (io a) = ψ a := fun a => RingHom.congr_fun hπio a
  have hψloc : IsLocalHom ψ := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨⟨f, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime P) f t
    have h1 : ψ (IsLocalization.mk' (Localization.AtPrime P) f t) * ψ₀ t = ψ₀ f := by
      rw [← hψalg, ← hψalg, ← map_mul, hspec]
    have h2 : IsUnit (ψ₀ f) := h1 ▸ ha.mul (hψunit t)
    have h3 : f ∈ P.primeCompl := by
      intro hf
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hψ₀cc, RingHom.mem_ker.1 hf] at h2
      exact not_isUnit_zero h2
    have h4 : IsUnit (algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) f) :=
      IsLocalization.map_units _ (⟨f, h3⟩ : P.primeCompl)
    rw [← hspec] at h4
    exact isUnit_of_mul_isUnit_left h4
  have hψflat : ψ.Flat := by
    let _ : Algebra (MvPolynomial (Fin e ⊕ σ') k) (MvPowerSeries (Fin e ⊕ σ') K) := ψ₀.toAlgebra
    let _ : Algebra (Localization.AtPrime P) (MvPowerSeries (Fin e ⊕ σ') K) := ψ.toAlgebra
    have : IsScalarTower (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P)
        (MvPowerSeries (Fin e ⊕ σ') K) :=
      IsScalarTower.of_algebraMap_eq fun x => (hψalg x).symm
    have h0 : Module.Flat (MvPolynomial (Fin e ⊕ σ') k) (MvPowerSeries (Fin e ⊕ σ') K) := hψ₀flat
    exact (Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl _).2 h0
  have hA : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hunit_of : ∀ a, IsUnit (io a) → IsUnit a := fun a h1 =>
    isUnit_of_map_unit ψ a (by rw [← hπio' a]; exact h1.map π)
  have hsurj : ∀ x : K, ∃ a, MvPowerSeries.constantCoeff (io a) = x := by
    let R0 : Subring K :=
      ((MvPowerSeries.constantCoeff : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K →+* K).comp io).range
    let F0 : Subfield K :=
      { R0 with
        inv_mem' := by
          intro x hx
          obtain ⟨a, rfl⟩ := hx
          by_cases h0 : ((MvPowerSeries.constantCoeff :
              MvPowerSeries (ζ ⊕ (s ⊕ σ')) K →+* K).comp io) a = 0
          · rw [h0, inv_zero]
            exact R0.zero_mem
          · have h2 : IsUnit a := hunit_of a
              (MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h0))
            refine ⟨↑h2.unit⁻¹, ?_⟩
            apply eq_inv_of_mul_eq_one_right
            rw [← map_mul, h2.mul_val_inv, map_one] }
    have hle : Subfield.closure (Set.range j₃ ∪ Set.range B') ≤ F0 := by
      rw [Subfield.closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) (MvPolynomial.C x), by
          simp [hioalg, hio₀cc, ε]⟩
      · exact ⟨algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) (MvPolynomial.X (Sum.inl i)), by
          simp [hioalg, hio₀cc, ε, c]⟩
    intro x
    have hx : x ∈ F0 := hle (hgen ▸ Subfield.mem_top x)
    exact hx
  choose lift hlift using hsurj
  have hres : ∀ x : K, ∃ a, MvPowerSeries.C x - io a ∈ seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K :=
    fun x => ⟨lift x, mem_seriesMaximalIdeal.2 (by rw [map_sub, hlift, MvPowerSeries.constantCoeff_C,
      sub_self])⟩
  have hC : Function.Injective (MvPowerSeries.C : K →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K) :=
    fun x y hxy => by simpa using congrArg MvPowerSeries.constantCoeff hxy
  have : CharP (MvPowerSeries (ζ ⊕ (s ⊕ σ')) K) p := charP_of_injective_ringHom hC p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set J := Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K)) with hJ
  have hvar : ∀ t, MvPowerSeries.X t ∈ J ∨ ∃ a, MvPowerSeries.X t - io a ∈
      seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ 2 := by
    rintro (z | i | x)
    · exact Or.inl (Ideal.subset_span ⟨z, rfl⟩)
    · right
      obtain ⟨coef, -, hcoef⟩ := hB.isPGenerating (j₃ (b i))
      set Fb : {i // i ∉ s} ⊕ Fin e → K := Sum.elim (fun l : {i // i ∉ s} => j₃ (b l)) B' with hFb
      let Fl : {i // i ∉ s} ⊕ Fin e → Localization.AtPrime P :=
        Sum.elim (fun l => algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) (MvPolynomial.C (b l.1)))
          (fun l => algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) (MvPolynomial.X (Sum.inl l)))
      have hFl : ∀ l, io (Fl l) = MvPowerSeries.C (Fb l) := by
        rintro (l | l)
        · simp [Fl, Fb, hioalg, io₀, hθb_not l.1 l.2]
        · simp [Fl, Fb, hioalg, io₀]
      refine ⟨algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) (MvPolynomial.C (b i)) -
        coef.sum (fun μ d => lift d ^ p * μ.prod fun l n => Fl l ^ n), ?_⟩
      have h1 : io (algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) (MvPolynomial.C (b i)) -
          coef.sum (fun μ d => lift d ^ p * μ.prod fun l n => Fl l ^ n)) =
          MvPowerSeries.C (j₃ (b i)) + MvPowerSeries.X (Sum.inr (Sum.inl i)) -
            coef.support.sum (fun μ => io (lift (coef μ)) ^ p *
              μ.support.prod fun l => MvPowerSeries.C (Fb l) ^ μ l) := by
        rw [map_sub, hioalg]
        simp only [io₀, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hθb_mem, Finsupp.sum,
          map_sum, map_mul, map_pow, Finsupp.prod, map_prod, hFl]
      have h2 : (MvPowerSeries.C (j₃ (b i)) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K) = coef.support.sum (fun μ =>
          MvPowerSeries.C (coef μ) ^ p * μ.support.prod fun l => MvPowerSeries.C (Fb l) ^ μ l) := by
        rw [← hcoef]
        unfold PBasis.combination PBasis.monomial
        simp only [Finsupp.sum, map_sum, map_mul, map_pow, Finsupp.prod, map_prod, hFb]
      rw [h1, h2, show ∀ X A B : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K, X - (B + X - A) = A - B from
        fun X A B => by ring, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun μ _ => ?_
      rw [← sub_mul, ← sub_pow_char]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hp2 (Ideal.pow_mem_pow ?_ p))
      exact mem_seriesMaximalIdeal.2 (by rw [map_sub, hlift, MvPowerSeries.constantCoeff_C, sub_self])
    · right
      refine ⟨algebraMap (MvPolynomial (Fin e ⊕ σ') k) (Localization.AtPrime P) (MvPolynomial.X (Sum.inr x)), ?_⟩
      rw [hioalg]
      simp [io₀]
  have hπJ : ∀ L, J ⊔ seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ L ≤
      (seriesMaximalIdeal (Fin e ⊕ σ') K ^ L).comap π := by
    intro L
    refine sup_le ?_ (Ideal.map_le_iff_le_comap.1 (hπm L))
    rw [Ideal.span_le]
    rintro _ ⟨z, rfl⟩
    simp [hπz]
  have hioM : ∀ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P),
      io a ∈ seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K := by
    intro a ha
    rw [mem_seriesMaximalIdeal]
    by_contra hne
    exact ha (hunit_of a (MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne)))
  refine riTay_kernel_mem_span_of_forall (fun n => ?_)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (IsLocalRing.maximalIdeal (MvPowerSeries (Fin e ⊕ σ') K) ^ M).comap ψ ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ n := by
    let _ : Algebra (Localization.AtPrime P) (MvPowerSeries (Fin e ⊕ σ') K) := ψ.toAlgebra
    have : Module.Flat (Localization.AtPrime P) (MvPowerSeries (Fin e ⊕ σ') K) := hψflat
    have : IsLocalHom (algebraMap (Localization.AtPrime P) (MvPowerSeries (Fin e ⊕ σ') K)) := hψloc
    exact flatLocal_exists_comap_pow_le n
  obtain ⟨a, ha⟩ := riTay_kernel_exists_sub_mem io J hres hvar (max M n) h
  have hψa : ψ a ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin e ⊕ σ') K) ^ M := by
    rw [← seriesMaximalIdeal_eq]
    have h1 := hπJ (max M n) ha
    rw [Ideal.mem_comap, map_sub, hh, zero_sub, Submodule.neg_mem_iff, hπio'] at h1
    exact Ideal.pow_le_pow_right (le_max_left _ _) h1
  have ha' : a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ n := hM hψa
  have hioa : io a ∈ seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ n := by
    have hmap : (IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ n).map io ≤
        seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) K ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hioM) n
    exact hmap (Ideal.mem_map_of_mem io ha')
  rw [show h = (h - io a) + io a by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mem_sup_right hioa)
  exact (sup_le_sup_left (Ideal.pow_le_pow_right (le_max_right M n)) J) ha

end MonicSystem

end LargeCharacteristic

end
