import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasis_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {t : ι' → A} (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (e : A ≃+* B) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (e ∘ t) := by
  have hm : ∀ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (e ∘ t) I = e (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I) := by
    intro I; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow]
  intro f
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hm, map_mul, map_pow]
  · intro b hb
    have hb' : e.symm f = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * (e.symm (b I)) ^ p := by
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hm, map_mul, map_pow, e.symm_apply_apply]
    have := hu (fun I => e.symm (b I)) hb'
    funext I
    have h2 := congrFun this I
    rw [← h2, e.apply_symm_apply]

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  {i : R →+* Ω} {j : S →+* Ω} {ι : R →+* S} {m : ℕ} {z : Fin m → R}

theorem TendsTo.pow_of_valuation_le_one {x : ℕ → Ω} {a : Ω} (ha : TendsTo w x a) (hx : ∀ n, w (x n) ≤ 1) (ha1 : w a ≤ 1) :
    ∀ k : ℕ, TendsTo w (fun n => x n ^ k) (a ^ k)
  | 0 => by simpa using TendsTo.const (w := w) (1 : Ω)
  | k + 1 => by
    have := (TendsTo.pow_of_valuation_le_one ha hx ha1 k).mul ha (fun n => by rw [Valuation.map_pow]; exact pow_le_one₀ (by positivity) (hx n)) ha1
    simpa [pow_succ] using this

theorem CompletionSetting.isLocalHom (h : CompletionSetting w i j ι z) : IsLocalHom ι := by
  refine ⟨fun r hr => ?_⟩
  rw [h.isUnit_iff_valuation_eq_one, h.comp] at hr
  exact h.isUnit_of_valuation_eq_one hr

theorem CompletionSetting.isPBasis_residue_comp {p : ℕ} [Fact p.Prime] (h : CompletionSetting w i j ι z) [IsLocalRing S] {e : ℕ} (W : Fin e → R)
    (hW : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (IsLocalRing.residue R ∘ W)) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (IsLocalRing.residue S ∘ (ι ∘ W)) := by
  have := h.isLocalHom
  have hbij : Function.Bijective (ResidueField.map ι) := by
    refine ⟨(ResidueField.map ι).injective, fun y => ?_⟩
    obtain ⟨s, rfl⟩ := residue_surjective y
    obtain ⟨r, hr⟩ := h.exists_valuation_sub_lt_one s
    refine ⟨residue R r, ?_⟩
    rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, h.mem_maximalIdeal_iff_valuation_lt_one, map_sub, h.comp,
      Valuation.map_sub_swap]
    exact hr
  have e := isPBasis_map_ringEquiv hW (RingEquiv.ofBijective _ hbij)
  have hfun : (RingEquiv.ofBijective _ hbij) ∘ (IsLocalRing.residue R ∘ W) = IsLocalRing.residue S ∘ (ι ∘ W) := by
    funext k
    simp [ResidueField.map_residue]
  rwa [hfun] at e

theorem CompletionSetting.isPBasis_comp_of_isThick {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] (h : CompletionSetting w i j ι z) {n : ℕ} (t : Fin n → R)
    (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (c : ℝ≥0) (hc : 0 < c)
    (hth : ∀ (a : (Fin n → Fin p) → R) (I : Fin n → Fin p),
      c * w (i (a I)) ^ p ≤ w (i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p))) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (ι ∘ t) := by
  have hm : ∀ J, j (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (ι ∘ t) J) = i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) := by
    intro J; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow, h.comp]
  have hmle : ∀ J, w (i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J)) ≤ 1 := fun J => h.le1 _
  have key : ∀ {X ε : ℝ≥0}, c * X ^ p < c * ε ^ p → X < ε := by
    intro X ε hX
    exact lt_of_pow_lt_pow_left₀ p (by positivity) (lt_of_mul_lt_mul_left hX (by positivity))
  have uniq : ∀ δ : (Fin n → Fin p) → Ω, (∀ J, δ J ∈ valuationClosure w (Set.range i)) →
      ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * δ J ^ p = 0 → ∀ J, δ J = 0 := by
    intro δ hδ h0 I
    apply eq_of_forall_valuation_sub_lt
    intro ε hε
    rw [sub_zero]
    set η : ℝ≥0 := min 1 c * ε with hηdef
    have hη : 0 < η := mul_pos (lt_min one_pos hc) hε
    choose x hx hxl using fun J => hδ J η hη
    choose b hb using hx
    have hsum : w (i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * b J ^ p)) < η ^ p := by
      have e : i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * b J ^ p) =
          ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * (x J - δ J) ^ p := by
        simp only [map_sum, map_mul, map_pow, hb, sub_pow_char, mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
      rw [e]
      apply valuation_sum_lt _ _ (pow_pos hη p)
      intro J _
      rw [Valuation.map_mul, Valuation.map_pow]
      calc w (i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J)) * w (x J - δ J) ^ p ≤ 1 * w (x J - δ J) ^ p :=
            mul_le_mul_of_nonneg_right (hmle J) (by positivity)
        _ < η ^ p := by
          rw [one_mul, Valuation.map_sub_swap]
          exact pow_lt_pow_left₀ (hxl J) (by positivity) hp.out.ne_zero
    have hηp : η ^ p ≤ c * ε ^ p := by
      rw [hηdef, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_trans (pow_le_of_le_one (by positivity) (min_le_left _ _) hp.out.ne_zero) (min_le_right _ _)
    have hbI : w (i (b I)) < ε := key (lt_of_le_of_lt (hth b I) (lt_of_lt_of_le hsum hηp))
    have hηε : η ≤ ε := by
      rw [hηdef]; exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by rw [one_mul])
    rw [show δ I = (δ I - x I) + i (b I) by rw [hb]; ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_lt_of_le (hxl I) hηε) hbI)
  intro f
  obtain ⟨x, hx, hxf⟩ := exists_tendsTo_of_mem_valuationClosure (h.mem_valuationClosure f)
  choose r hr using hx
  choose a ha using fun k => (ht (r k)).exists
  have hcauchy : ∀ J, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N, w (i (a k J) - i (a l J)) < ε := by
    intro J ε hε
    obtain ⟨N, hN⟩ := hxf (c * ε ^ p) (by positivity)
    refine ⟨N, fun k hk l hl => key ?_⟩
    have h1 := hth (fun J => a k J - a l J) J
    have e : i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * (a k J - a l J) ^ p) = x k - x l := by
      rw [← hr k, ← hr l, ha k, ha l]
      simp only [map_sum, map_mul, map_pow, map_sub, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [e, map_sub] at h1
    calc c * w (i (a k J) - i (a l J)) ^ p ≤ w (x k - x l) := h1
      _ < c * ε ^ p := by
        rw [show x k - x l = (x k - j f) - (x l - j f) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hN k hk) (hN l hl))
  choose b hb using fun J => h.compl (fun k => i (a k J)) (hcauchy J)
  have hbcl : ∀ J, b J ∈ valuationClosure w (Set.range i) := fun J => mem_valuationClosure_of_tendsTo (fun k => ⟨a k J, rfl⟩) (hb J)
  choose A hA using fun J => (h.range (b J)).2 (hbcl J)
  have hb1 : ∀ J, w (b J) ≤ 1 := fun J => by rw [← hA J]; exact h.valuation_image_le_one _
  have hlim : j f = ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * b J ^ p := by
    have t1 : TendsTo w (fun k => ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * i (a k J) ^ p)
        (∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * b J ^ p) :=
      TendsTo.sum _ fun J _ => (TendsTo.pow_of_valuation_le_one (w := w) (x := fun k => i (a k J)) (hb J) (fun k => h.le1 _) (hb1 J) p).const_mul _ (hmle J)
    have t2 : TendsTo w (fun k => ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * i (a k J) ^ p) (j f) := by
      have : (fun k => ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * i (a k J) ^ p) = x := by
        funext k; rw [← hr k, ha k]; simp only [map_sum, map_mul, map_pow]
      rw [this]; exact hxf
    exact t2.unique t1
  refine ⟨A, ?_, ?_⟩
  · apply h.inj
    rw [hlim, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, hm, hA]
  · intro b' hb'
    funext J
    have hδ := uniq (fun J => j (b' J) - j (A J)) (fun J => by rw [← map_sub]; exact h.mem_valuationClosure _) (by
      have e1 : j f = ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * j (b' J) ^ p := by
        rw [hb', map_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_mul, map_pow, hm]
      have e2 : j f = ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * j (A J) ^ p := by
        rw [hlim]; simp only [hA]
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← e1, ← e2, sub_self]) J
    exact h.inj (sub_eq_zero.1 hδ)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
