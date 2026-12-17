import Foliation.Curves.Local.Derivations.HenselisationNormalFormStatements
import Foliation.Curves.Local.Derivations.HenselizationInCompletion
import Foliation.Curves.Local.Derivations.UltrametricNormLemmas

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

section

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem exists_mem_ne_zero_norm_lt (K : IntermediateField k Ω) (h : ∃ a ∈ K, a ≠ 0 ∧ ‖a‖ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ b ∈ K, b ≠ 0 ∧ ‖b‖ < ε := by
  obtain ⟨a, haK, ha0, ha1⟩ := h
  obtain ⟨c, hcK, hc0, hc1⟩ : ∃ c ∈ K, c ≠ 0 ∧ ‖c‖ < 1 := by
    rcases lt_or_gt_of_ne ha1 with h | h
    · exact ⟨a, haK, ha0, h⟩
    · refine ⟨a⁻¹, inv_mem haK, inv_ne_zero ha0, ?_⟩
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hc1
  exact ⟨c ^ n, pow_mem hcK n, pow_ne_zero n hc0, by rw [norm_pow]; exact hn⟩

theorem exists_pos_le_on_multiset (D : Multiset Ω) (g : Ω → ℝ) (hg : ∀ x ∈ D, 0 < g x) :
    ∃ ε > 0, ∀ x ∈ D, ε ≤ g x := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons r s ih =>
    obtain ⟨ε, hε, hs⟩ := ih (fun x hx => hg x (Multiset.mem_cons_of_mem hx))
    refine ⟨min ε (g r), lt_min hε (hg r (Multiset.mem_cons_self _ _)), fun x hx => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs x hx)

theorem coe_eval₂_inclusion (K E : IntermediateField k Ω) (hle : K ≤ E) (p : K[X]) (e : E) :
    ((p.eval₂ (IntermediateField.inclusion hle : K →+* E) e : E) : Ω) =
      p.eval₂ (algebraMap K Ω) (e : Ω) := by
  have := Polynomial.hom_eval₂ p (IntermediateField.inclusion hle : K →+* E)
    (algebraMap E Ω) e
  rw [show (algebraMap K Ω) = (algebraMap E Ω).comp (IntermediateField.inclusion hle : K →+* E)
    from RingHom.ext fun _ => rfl]
  exact this

theorem isAlgebraic_of_mem_algClosureInCompletion {K : IntermediateField k Ω} {x : Ω} (hx : x ∈ algClosureInCompletion K) :
    IsAlgebraic K x := by
  have : x ∈ algebraicClosure K Ω := hx
  exact mem_algebraicClosure_iff.mp this

end

end

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem exists_normalForm_of_mem_henselizationField (K : IntermediateField k Ω) : HenselianFieldNormalForm K := by
  intro hstd hle h hKh
  classical
  have hxc : (h : Ω) ∈ completionIn K := Kh_subset_completionIn K hstd hKh
  obtain ⟨hch, hU, hS⟩ := hstd
  have := hch; have := hU; have := hS.isAlgClosed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set x : Ω := (h : Ω) with hxdef
  have hxKa : x ∈ algClosureInCompletion K := h.2
  have hxint : IsIntegral K x := (isAlgebraic_of_mem_algClosureInCompletion hxKa).isIntegral

  set fΩ := (minpoly K x).map (algebraMap K Ω) with hfΩ
  have hf0 : fΩ ≠ 0 := ((minpoly.monic hxint).map _).ne_zero
  obtain ⟨δ, hδ, hδR⟩ := exists_pos_le_on_multiset (fΩ.roots.filter (· ≠ x)) (fun r => ‖r - x‖)
    (fun r hr => norm_pos_iff.2 (sub_ne_zero.2 (Multiset.mem_filter.1 hr).2))
  obtain ⟨b, hbK, hb0, hbδ⟩ := exists_mem_ne_zero_norm_lt K hS.exists_norm_ne_one hδ
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
  obtain ⟨a, haK, hxa⟩ : ∃ a ∈ K, ‖x - a‖ < ‖b‖ := by
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hxc ‖b‖ hbpos
    exact ⟨a, ha, by rwa [dist_eq_norm] at hd⟩
  set d := x - a + b with hddef
  have hd : ‖d‖ = ‖b‖ := by
    rw [hddef, add_comm]; exact ultrametric_norm_add_eq_left hxa
  have hd0 : d ≠ 0 := by intro h0; rw [h0, norm_zero] at hd; exact hb0 (norm_eq_zero.1 hd.symm)
  set η := (x - a) / d with hηdef
  have hη1 : ‖η‖ < 1 := by rw [hηdef, norm_div, hd]; exact (div_lt_one hbpos).2 hxa
  have h1η : 1 - η = b / d := by rw [hηdef]; field_simp; rw [hddef]; ring
  have h1η0 : 1 - η ≠ 0 := by rw [h1η]; exact div_ne_zero hb0 hd0
  have hxη : x = a + b * η / (1 - η) := by
    rw [h1η, hηdef]; field_simp; ring
  have hηKa : η ∈ algClosureInCompletion K := by
    have hK : ∀ y ∈ K, y ∈ algClosureInCompletion K := fun y hy => hle hy
    exact div_mem (sub_mem hxKa (hK a haK)) (add_mem (sub_mem hxKa (hK a haK)) (hK b hbK))
  have hηint : IsIntegral K η := (isAlgebraic_of_mem_algClosureInCompletion hηKa).isIntegral

  have hroots : ∀ s : Ω, aeval s (minpoly K η) = 0 → s = η ∨ ‖s‖ = 1 := by
    intro s hs
    have hsr : s ∈ (minpoly K η).aroots Ω := by
      exact mem_aroots'.2
        ⟨(Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).2 (minpoly.ne_zero hηint), hs⟩
    set ι := IntermediateField.adjoin K {η}
    set g : ι := IntermediateField.AdjoinSimple.gen K η
    have hg : (g : Ω) = η := rfl
    obtain ⟨ψ, hψη⟩ : ∃ ψ : ι →ₐ[K] Ω, ψ g = s :=
      ⟨(IntermediateField.algHomAdjoinIntegralEquiv K hηint).symm ⟨s, hsr⟩,
        IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hηint ⟨s, hsr⟩⟩
    have hg1 : (1 : ι) - g ≠ 0 := by
      intro h0; apply h1η0
      have := congrArg (fun z : ι => (z : Ω)) h0
      simpa [hg] using this
    set xι : ι := algebraMap K ι ⟨a, haK⟩ + algebraMap K ι ⟨b, hbK⟩ * g / (1 - g) with hxι
    have hxιx : (xι : Ω) = x := by
      rw [hxη, hxι]
      simp [hg]
    have hfx : aeval xι (minpoly K x) = 0 := by
      apply (algebraMap ι Ω).injective
      rw [← aeval_algebraMap_apply, _root_.map_zero]
      exact hxιx ▸ minpoly.aeval K x
    set x' := ψ xι
    have hx' : aeval x' (minpoly K x) = 0 := by rw [aeval_algHom_apply, hfx, _root_.map_zero]
    have hs1 : 1 - s ≠ 0 := by
      have := (_root_.map_ne_zero_iff ψ ψ.injective).2 hg1
      rwa [_root_.map_sub, _root_.map_one, hψη] at this
    have hx'e : x' = a + b * s / (1 - s) := by
      simp only [x', hxι, _root_.map_add, _root_.map_mul, map_div₀, _root_.map_sub, _root_.map_one, AlgHom.commutes]
      rw [hψη]; rfl
    have hkey : s * (x' - a + b) = x' - a := by
      rw [hx'e]; field_simp; ring
    by_cases hxx : x' = x
    · left
      rw [hxx] at hkey
      rw [hηdef, eq_div_iff hd0, ← hkey]
    · right
      have hmem : x' ∈ fΩ.roots.filter (· ≠ x) := by
        refine Multiset.mem_filter.2 ⟨?_, hxx⟩
        rw [mem_roots hf0, IsRoot.def, hfΩ, eval_map_algebraMap]; exact hx'
      have hfar : ‖b‖ < ‖x' - x‖ := lt_of_lt_of_le hbδ (hδR x' hmem)
      have hx'a : ‖x' - a‖ = ‖x' - x‖ := by
        have e : x' - a = (x' - x) + (x - a) := by ring
        rw [e]; exact ultrametric_norm_add_eq_left (lt_trans hxa hfar)
      have hden : ‖x' - a + b‖ = ‖x' - a‖ := ultrametric_norm_add_eq_left (hx'a ▸ hfar)
      have hden0 : x' - a + b ≠ 0 := by
        intro h0; rw [h0, norm_zero, hx'a] at hden; linarith [hbpos, hfar]
      have hs : s = (x' - a) / (x' - a + b) := by rw [eq_div_iff hden0, hkey]
      rw [hs, norm_div, hden, div_self]
      rw [hx'a]; linarith [hbpos, hfar]

  set M := (minpoly K η).map (algebraMap K Ω) with hM
  have hMmon : M.Monic := (minpoly.monic hηint).map _
  have hM0 : M ≠ 0 := hMmon.ne_zero
  have hsp : M.Splits := IsAlgClosed.splits M
  set R := M.roots with hR
  have hnd : R.Nodup := nodup_roots ((minpoly.irreducible hηint).separable.map)
  have hηR : η ∈ R := by
    rw [hR, mem_roots hM0, IsRoot.def, hM, eval_map_algebraMap]; exact minpoly.aeval K η
  have hRroot : ∀ r ∈ R, aeval r (minpoly K η) = 0 := by
    intro r hr
    rw [hR, mem_roots hM0, IsRoot.def, hM, eval_map_algebraMap] at hr; exact hr
  set R' := R.erase η with hR'
  have hRcons : R = η ::ₘ R' := (Multiset.cons_erase hηR).symm
  have hηR' : η ∉ R' := hnd.notMem_erase
  have hR'1 : ∀ r ∈ R', ‖r‖ = 1 := by
    intro r hr
    have hrR : r ∈ R := by rw [hRcons]; exact Multiset.mem_cons_of_mem hr
    rcases hroots r (hRroot r hrR) with h | h
    · exact absurd (h ▸ hr) hηR'
    · exact h
  have hR1 : ∀ r ∈ R, ‖r‖ ≤ 1 := by
    intro r hr; rw [hRcons] at hr
    rcases Multiset.mem_cons.1 hr with h | h
    · rw [h]; exact hη1.le
    · exact (hR'1 r h).le
  have hMprod : M = (R.map (fun r => X - C r)).prod := hsp.eq_prod_roots_of_monic hMmon
  set M' := (R'.map (fun r => X - C r)).prod with hM'
  have hMM' : M = M' * (X - C η) := by
    rw [hMprod, hRcons, Multiset.map_cons, Multiset.prod_cons, mul_comm]
  have hMc : ∀ i, ‖M.coeff i‖ ≤ 1 := fun i => by
    rw [hMprod]; exact norm_coeff_prod_X_sub_C_le_one R hR1 i
  have hM'c : ∀ i, ‖M'.coeff i‖ ≤ 1 := fun i =>
    norm_coeff_prod_X_sub_C_le_one R' (fun r hr => (hR'1 r hr).le) i
  have hM'0 : ‖M'.coeff 0‖ = 1 := by
    rw [coeff_zero_eq_eval_zero, hM', eval_multiset_prod, Multiset.map_map]
    apply norm_multiset_prod_eq_one_of_forall
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    simp only [Function.comp, eval_sub, eval_X, eval_C, zero_sub, norm_neg]
    exact hR'1 r hr
  have hMc0 : ‖M.coeff 0‖ < 1 := by
    rw [hMM', mul_coeff_zero, norm_mul, hM'0, one_mul]
    simpa using hη1
  have hMc1 : ‖M.coeff 1‖ = 1 := by
    have := @coeff_mul_X_sub_C _ _ M' η 0
    rw [zero_add] at this
    rw [hMM', this, ultrametric_norm_sub_eq_left, hM'0]
    rw [hM'0, norm_mul]
    calc ‖M'.coeff 1‖ * ‖η‖ ≤ 1 * ‖η‖ := mul_le_mul_of_nonneg_right (hM'c 1) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hη1
  have hcoef : ∀ i, (((minpoly K η).coeff i : K) : Ω) = M.coeff i := fun i => by
    rw [hM, coeff_map]; rfl

  let ηE : algClosureInCompletion K := ⟨η, hηKa⟩
  let aK : K := ⟨a, haK⟩
  let bK : K := ⟨b, hbK⟩
  refine ⟨⟨minpoly K η, C aK * (1 - X) + C bK * X, 1 - X, ηE, minpoly.monic hηint,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; rw [NormalModule.nu_nonneg_iff_norm_le_one, hcoef]; exact hMc i
  · rw [NormalModule.nu_pos_iff_norm_lt_one, ← coeff_zero_eq_eval_zero, hcoef]; exact hMc0
  · rw [NormalModule.nu_eq_zero_iff_norm_eq_one, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp only [zero_add, Nat.cast_zero, mul_one]
    rw [hcoef]; exact hMc1
  · rw [NormalModule.nu_pos_iff_norm_lt_one]; exact hη1
  · apply Subtype.ext
    rw [coe_eval₂_inclusion]
    show (minpoly K η).eval₂ (algebraMap K Ω) η = 0
    rw [← aeval_def]; exact minpoly.aeval K η
  · intro h0
    have := congrArg (fun z : algClosureInCompletion K => (z : Ω)) h0
    simp only [coe_eval₂_inclusion] at this
    apply h1η0
    simpa using this
  · apply Subtype.ext
    rw [IntermediateField.coe_div, coe_eval₂_inclusion, coe_eval₂_inclusion]
    show x = _
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_sub, eval₂_one, eval₂_X]
    show x = (a * (1 - η) + b * η) / (1 - η)
    rw [h1η, hηdef]; field_simp; ring

end Foliation.Curves.Local.Derivations
