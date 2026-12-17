import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Polynomial

section Prim

variable {Q : Type*} [CommRing Q] [IsDomain Q] [UniqueFactorizationMonoid Q] {E : Type*} [Field E]

theorem exists_annihilatingPoly_not_all_coeff_dvd_prime (φ : Q →+* E) (hφ : Function.Injective φ) {π : Q} (hπ : Prime π) (x : E) :
    ∀ f : Q[X], f ≠ 0 → f.eval₂ φ x = 0 → ∃ g : Q[X], g.eval₂ φ x = 0 ∧ ∃ i, ¬ π ∣ g.coeff i := by
  intro f
  induction h : f.leadingCoeff using (wellFounded_dvdNotUnit (α := Q)).induction generalizing f with
  | _ a ih =>
    intro hf0 hfx
    by_cases hall : ∀ i, π ∣ f.coeff i
    · obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff π f).2 hall
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hf0
      have hgx : g.eval₂ φ x = 0 := by
        rw [eval₂_mul, eval₂_C] at hfx
        exact (mul_eq_zero.1 hfx).resolve_left (fun h0 => hπ.ne_zero (hφ (by rw [h0, _root_.map_zero])))
      refine ih g.leadingCoeff ⟨leadingCoeff_ne_zero.2 hg0, π, hπ.not_isUnit, ?_⟩ g rfl hg0 hgx
      rw [← h, leadingCoeff_mul, leadingCoeff_C, mul_comm]
    · push Not at hall
      exact ⟨f, hfx, hall⟩

end Prim

theorem coeff_mem_of_root_mod_prime {D : Type*} [CommRing D] {q₁ q : Ideal D} (hq₁ : q₁.IsPrime) (hle : q₁ ≤ q) {x : D} (hx : x ∈ q)
    (hx1 : x ∉ q₁) : ∀ (n : ℕ) (g : D[X]), g.natDegree ≤ n → g.eval x ∈ q₁ → (∀ i, g.coeff i ∈ q → g.coeff i ∈ q₁) →
      ∀ i, g.coeff i ∈ q := by
  intro n
  induction n with
  | zero =>
    intro g hg hev _ i
    rw [eq_C_of_natDegree_le_zero hg] at hev ⊢
    rw [eval_C] at hev
    rw [coeff_C]; split_ifs
    · exact hle hev
    · exact q.zero_mem
  | succ n ih =>
    intro g hg hev hco
    have e : g.eval x = g.coeff 0 + x * (divX g).eval x := by
      conv_lhs => rw [← divX_mul_X_add g]
      rw [eval_add, eval_mul, eval_X, eval_C]; ring
    have h0 : g.coeff 0 ∈ q := by
      have : g.coeff 0 = g.eval x - x * (divX g).eval x := by rw [e]; ring
      rw [this]; exact q.sub_mem (hle hev) (q.mul_mem_right _ hx)
    have h1 : (divX g).eval x ∈ q₁ := by
      have : x * (divX g).eval x = g.eval x - g.coeff 0 := by rw [e]; ring
      exact (hq₁.mem_or_mem (this ▸ q₁.sub_mem hev (hco 0 h0))).resolve_left hx1
    have hd : (divX g).natDegree ≤ n := by
      have := natDegree_divX_eq_natDegree_tsub_one (p := g); omega
    have h2 := ih (divX g) hd h1 (fun i hi => by rw [coeff_divX] at hi ⊢; exact hco _ hi)
    intro i
    rcases i with _ | i
    · exact h0
    · rw [← coeff_divX]; exact h2 i

theorem no_prime_chain_of_algebraic_over_ufd {Q D E : Type*} [CommRing Q] [IsDomain Q] [UniqueFactorizationMonoid Q] [CommRing D] [Field E]
    (ψ : Q →+* D) (j : D →+* E) (hj : Function.Injective j) (hφ : Function.Injective (j.comp ψ))
    (halg : ∀ z : D, ∃ f : Q[X], f ≠ 0 ∧ f.eval₂ (j.comp ψ) (j z) = 0)
    {q₁ q : Ideal D} (hq₁ : q₁.IsPrime) (h0 : q₁ ≠ ⊥) (hlt : q₁ < q)
    (hht : ∀ Q₁ : Ideal Q, Q₁.IsPrime → Q₁ ≠ ⊥ → Q₁ ≤ q.comap ψ → Q₁ = q.comap ψ) : False := by
  have hev : ∀ (f : Q[X]) (z : D), f.eval₂ (j.comp ψ) (j z) = 0 → (f.map ψ).eval z = 0 := by
    intro f z h
    apply hj
    rw [_root_.map_zero, eval_map, hom_eval₂]; exact h
  haveI : IsDomain D := hj.isDomain

  have hQ1 : q₁.comap ψ ≠ ⊥ := by
    intro hb
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨f, hf0, hfy⟩ := halg y
    have := coeff_mem_of_root_mod_prime (q₁ := ⊥) (q := q₁) Ideal.isPrime_bot bot_le hy (by simpa using hy0) _ (f.map ψ) le_rfl
      (by rw [hev f y hfy]; exact Ideal.zero_mem _)
      (fun i hi => by
        rw [coeff_map] at hi ⊢
        have : f.coeff i ∈ q₁.comap ψ := hi
        rw [hb, Ideal.mem_bot] at this
        rw [this, _root_.map_zero]; exact Ideal.zero_mem _)
    apply hf0
    ext i
    have h2 : f.coeff i ∈ q₁.comap ψ := by have := this i; rwa [coeff_map] at this
    rw [hb, Ideal.mem_bot] at h2
    rw [h2, coeff_zero]
  haveI := hq₁
  have hp1 : (q₁.comap ψ).IsPrime := Ideal.comap_isPrime ψ q₁
  have heq : q₁.comap ψ = q.comap ψ := hht _ hp1 hQ1 (Ideal.comap_mono hlt.le)
  obtain ⟨π, hπ1, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hp1 hQ1
  have hspan : Ideal.span {π} = q.comap ψ :=
    hht _ ((Ideal.span_singleton_prime hπ.ne_zero).2 hπ) (by simpa using hπ.ne_zero)
      ((Ideal.span_singleton_le_iff_mem _).2 (heq ▸ hπ1))
  obtain ⟨x, hx, hx1⟩ := SetLike.exists_of_lt hlt
  obtain ⟨f, hf0, hfx⟩ := halg x
  obtain ⟨g, hgx, i, hi⟩ := exists_annihilatingPoly_not_all_coeff_dvd_prime (j.comp ψ) hφ hπ (j x) f hf0 hfx
  have := coeff_mem_of_root_mod_prime hq₁ hlt.le hx hx1 _ (g.map ψ) le_rfl (by rw [hev g x hgx]; exact Ideal.zero_mem _)
    (fun i hi => by
      rw [coeff_map] at hi ⊢
      have : g.coeff i ∈ q₁.comap ψ := heq ▸ (hi : g.coeff i ∈ q.comap ψ)
      exact this) i
  rw [coeff_map] at this
  exact hi (Ideal.mem_span_singleton.1 (hspan ▸ (this : g.coeff i ∈ q.comap ψ)))

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem maximalIdeal_isPrincipal_of_height_le_one (B W : Subalgebra k E) (hBW : B ≤ W) [IsLocalRing B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] (𝔪 : Ideal W) [𝔪.IsPrime]
    (hm : 𝔪.comap (Subalgebra.inclusion hBW).toRingHom = maximalIdeal B)
    {Q : Type*} [CommRing Q] [IsDomain Q] [UniqueFactorizationMonoid Q] (φ : Q →+* W)
    (hφ : Function.Injective (W.val.toRingHom.comp φ)) (hint : ∀ a, IsIntegral B (φ a : E))
    (halg : ∀ z : W, ∃ f : Q[X], f ≠ 0 ∧ f.eval₂ (W.val.toRingHom.comp φ) (z : E) = 0)
    (hht : ∀ Q₁ : Ideal Q, Q₁.IsPrime → Q₁ ≠ ⊥ → Q₁ ≤ 𝔪.comap φ → Q₁ = 𝔪.comap φ) :
    (maximalIdeal B).IsPrincipal := by
  let D : Subalgebra k E := (integralClosure B E).restrictScalars k ⊓ W
  have hBD : B ≤ D := fun b hb => ⟨isIntegral_algebraMap (x := (⟨b, hb⟩ : B)), hBW hb⟩
  have hDW : D ≤ W := inf_le_right
  letI : Algebra B D := (Subalgebra.inclusion hBD).toRingHom.toAlgebra
  haveI : IsScalarTower B D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul B D := (faithfulSMul_iff_algebraMap_injective B D).2 (Subalgebra.inclusion_injective hBD)
  haveI : Algebra.IsIntegral B D := ⟨fun z =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom B D E) Subtype.val_injective).1 z.2.1⟩
  let q : Ideal D := 𝔪.comap (Subalgebra.inclusion hDW).toRingHom
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  haveI : q.LiesOver (maximalIdeal B) := ⟨by rw [← hm]; rfl⟩
  let ψ : Q →+* D :=
    { toFun := fun a => ⟨φ a, hint a, (φ a).2⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun a b => Subtype.ext (by simp) }
  suffices hs : IsIntegrallyClosed B ∧ ∀ P : Ideal B, P ≠ ⊥ → P.IsPrime → P = maximalIdeal B from
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 4 5).1 hs
  refine ⟨inferInstance, fun P hP0 hP => ?_⟩
  by_contra hne
  have hlt : P < maximalIdeal B := lt_of_le_of_ne (le_maximalIdeal hP.ne_top) hne
  haveI := hP
  obtain ⟨q₁, hq₁, hp, hl⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := P) (q := maximalIdeal B) q hlt
  refine no_prime_chain_of_algebraic_over_ufd ψ D.val.toRingHom Subtype.val_injective hφ (fun z => halg ⟨z, z.2.2⟩) hp ?_ hq₁ hht
  intro hb
  apply hP0
  rw [hl.over, hb]
  exact Ideal.comap_bot_of_injective _ (Subalgebra.inclusion_injective hBD)

theorem mem_of_saturated_relations (B W : Subalgebra k E) (hBW : B ≤ W) [IsLocalRing B] (hpr : (maximalIdeal B).IsPrincipal)
    {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] (M : Matrix ρ ι B)
    (hind : ∀ d : ρ → E, (∀ q, ∑ j, d j * (M j q : E) = 0) → ∀ j, d j = 0)
    (hsat : ∀ d : ρ → E, (∀ q, ∑ j, d j * (M j q : E) ∈ B) → ∀ j, d j ∈ B)
    (c : ρ → E) (hc : ∀ q, ∑ j, c j * (M j q : E) ∈ W) : ∀ j, c j ∈ W := by
  obtain ⟨π, hπ⟩ := hpr
  have hres : ∀ d : ρ → B, (∀ q, ∑ j, d j * M j q ∈ maximalIdeal B) → ∀ j, d j ∈ maximalIdeal B := by
    intro d hd j
    have hd' : ∀ q, ∃ e : B, ∑ j, (d j : E) * (M j q : E) = (e : E) * π := by
      intro q
      have := hd q
      rw [hπ] at this
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 this
      exact ⟨e, by have := congrArg Subtype.val he; push_cast at this; exact this.symm⟩
    by_cases h0 : (π : E) = 0
    · have := hind (fun j => d j) (fun q => by obtain ⟨e, he⟩ := hd' q; rw [he, h0, mul_zero]) j
      rw [(Subtype.ext this : d j = 0)]; exact Ideal.zero_mem _
    · have := hsat (fun j => (d j : E) / π) (fun q => by
        obtain ⟨e, he⟩ := hd' q
        have e2 : ∑ j, (d j : E) / π * (M j q : E) = e := by
          rw [← mul_div_cancel_right₀ (e : E) h0, ← he, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e2]; exact e.2) j
      rw [hπ]
      exact Ideal.mem_span_singleton'.2 ⟨⟨_, this⟩, Subtype.ext (div_mul_cancel₀ _ h0)⟩
  let Mb : Matrix ρ ι (ResidueField B) := M.map (residue B)
  have hinj : LinearMap.ker (Matrix.vecMulLinear Mb) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    choose d hd using fun j => residue_surjective (v j)
    funext j
    rw [← hd j, Pi.zero_apply, residue_eq_zero_iff]
    refine hres d (fun q => ?_) j
    rw [← residue_eq_zero_iff, _root_.map_sum]
    have := congrFun hv q
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.zero_apply, Mb, Matrix.map_apply] at this
    simpa only [_root_.map_mul, hd] using this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  choose N hN using fun (p : ι × ρ) => residue_surjective (g (Pi.single p.1 1) p.2)
  let N0 : Matrix ι ρ B := fun q j => N (q, j)
  have hU : (M * N0).map (residue B) = 1 := by
    ext j j'
    have h1 : g (Matrix.vecMulLinear Mb (Pi.single j 1)) = Pi.single j 1 := LinearMap.congr_fun hg _
    have h2 : Matrix.vecMulLinear Mb (Pi.single j 1) = ∑ q, Mb j q • (Pi.single q 1 : ι → ResidueField B) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2, _root_.map_sum] at h1
    have h3 := congrFun h1 j'
    simp only [_root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
    rw [Matrix.map_apply, Matrix.mul_apply, _root_.map_sum, Matrix.one_apply]
    simp only [_root_.map_mul, N0, hN]
    rw [show (∑ q, residue B (M j q) * g (Pi.single q 1) j') = _ from h3, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hdet : IsUnit (M * N0).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, hU, Matrix.det_one]
    exact one_ne_zero
  have hI : M * (N0 * (M * N0)⁻¹) = 1 := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  intro j
  have e : c j = ∑ q, (∑ i, c i * (M i q : E)) * ((N0 * (M * N0)⁻¹) q j : B) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ q, c i * (M i q : E) * ((N0 * (M * N0)⁻¹) q j : B) = c i * ((1 : Matrix ρ ρ B) i j : B) := by
      intro i
      rw [← hI, Matrix.mul_apply]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
    simp only [this, Matrix.one_apply]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi]; simp) (fun h => absurd (Finset.mem_univ j) h)]
    simp
  rw [e]
  exact W.sum_mem fun q _ => W.mul_mem (hc q) (hBW (Subtype.property _))

end Foliation.AllRanks.Local.TerminalCase
