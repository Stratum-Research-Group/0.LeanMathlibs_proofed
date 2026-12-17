import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def powerSeriesOver (R : Subalgebra vk.integer K) (σ : Type) : Subring (MvPowerSeries σ K) :=
  (MvPowerSeries.map (σ := σ) R.val.toRingHom).range

theorem mem_span_iff_mem_submoduleSpan {R : Subalgebra vk.integer K} {S : Set K} {x : K} :
    x ∈ span R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem hasCoeffsIn_iff_mem_range_map {σ : Type} (R : Subalgebra vk.integer K) (F : MvPowerSeries σ K) :
    HasCoeffsIn (R : Set K) F ↔ F ∈ powerSeriesOver R σ := by
  constructor
  · intro h
    have h' : ∀ d, coeff d F ∈ R := h
    let G : MvPowerSeries σ R := fun d => ⟨coeff d F, h' d⟩
    refine ⟨G, ?_⟩
    ext d
    rw [coeff_map]
    rfl
  · rintro ⟨G, rfl⟩ d
    rw [coeff_map]
    exact (coeff d G).2

theorem hasCoeffsIn_span_mul_of_hasCoeffsIn {σ : Type} {R : Subalgebra vk.integer K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (span R S) G) : HasCoeffsIn (span R S) (F * G) := by
  classical
  intro d
  rw [coeff_mul, mem_span_iff_mem_submoduleSpan]
  refine Submodule.sum_mem _ (fun p _ => ?_)
  exact (Submodule.span R S).smul_mem (⟨_, hF p.1⟩ : R) (hG p.2)

theorem hasCoeffsIn_inv_and_mul_inv_eq_one {σ : Type} {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hu : IsUnitIn R (constantCoeff F)) :
    HasCoeffsIn (R : Set K) F⁻¹ ∧ F * F⁻¹ = 1 := by
  have h0 : constantCoeff F ≠ 0 := hu.2.1
  have hinv : F * F⁻¹ = 1 := MvPowerSeries.mul_inv_cancel F h0
  refine ⟨?_, hinv⟩
  obtain ⟨G, hG⟩ := (hasCoeffsIn_iff_mem_range_map R F).1 hF
  let u : Rˣ := ⟨⟨constantCoeff F, hu.1⟩, ⟨(constantCoeff F)⁻¹, hu.2.2⟩,
    Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩
  have hc : constantCoeff G = u.val := by
    apply Subtype.ext
    show ((constantCoeff G : R) : K) = constantCoeff F
    rw [← hG, constantCoeff_map]
    rfl
  have h1 : G * invOfUnit G u = 1 := mul_invOfUnit G u hc
  have h2 : F * map R.val.toRingHom (invOfUnit G u) = 1 := by
    rw [← hG, ← map_mul, h1, map_one]
  have h3 : map R.val.toRingHom (invOfUnit G u) = F⁻¹ := by
    calc _ = F⁻¹ * (F * map R.val.toRingHom (invOfUnit G u)) := by
            rw [← mul_assoc, mul_comm F⁻¹ F, hinv, one_mul]
      _ = F⁻¹ := by rw [h2, mul_one]
  rw [← h3]
  exact (hasCoeffsIn_iff_mem_range_map R _).2 ⟨_, rfl⟩

theorem hasCoeffsIn_finsuppProd_pow {σ σ' : Type} {R : Subalgebra vk.integer K} {c : σ → MvPowerSeries σ' K}
    (hc : ∀ i, HasCoeffsIn (R : Set K) (c i)) (d : σ →₀ ℕ) :
    HasCoeffsIn (R : Set K) (d.prod fun s e => c s ^ e) := by
  rw [hasCoeffsIn_iff_mem_range_map]
  unfold Finsupp.prod
  exact Subring.prod_mem _ (fun s _ => Subring.pow_mem _ ((hasCoeffsIn_iff_mem_range_map R _).1 (hc s)) _)

theorem hasCoeffsIn_span_subst_of_hasCoeffsInWithoutConstant {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} {S : Set K}
    {c : σ → MvPowerSeries σ' K} {F : MvPowerSeries σ K} (hc : HasCoeffsInWithoutConstant (R : Set K) c)
    (hF : HasCoeffsIn (span R S) F) : HasCoeffsIn (span R S) (subst c F) := by
  intro e
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero (fun i => (hc i).2)
  rw [coeff_subst ha]
  refine finsum_induction (fun x => x ∈ span R S) (Submodule.zero_mem _)
    (fun x y hx hy => Submodule.add_mem _ hx hy) (fun d => ?_)
  have h1 := hasCoeffsIn_finsuppProd_pow (fun i => (hc i).1) d e
  show _ ∈ Submodule.span R S
  rw [smul_eq_mul, mul_comm]
  exact (Submodule.span R S).smul_mem (⟨_, h1⟩ : R) (hF d)

theorem eq_single_of_degree_eq_one {σ : Type} (d : σ →₀ ℕ) (h : Finsupp.degree d = 1) :
    ∃ i, d = Finsupp.single i 1 := by
  have hd : d ≠ 0 := by rintro rfl; simp at h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd
  refine ⟨i, ?_⟩
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    omega
  have hsplit : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
  have h2 : Finsupp.degree (d - Finsupp.single i 1) = 0 := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [hsplit, h2, zero_add]

theorem constantCoeff_and_linearCoeff_subst_of_constantCoeff_eq_zero {σ σ' : Type} [Fintype σ] {c : σ → MvPowerSeries σ' K} (F : MvPowerSeries σ K)
    (j : σ') (hc : ∀ i, constantCoeff (c i) = 0) :
    constantCoeff (subst c F) = constantCoeff F ∧
    coeff (Finsupp.single j 1) (subst c F) =
      ∑ i, coeff (Finsupp.single i 1) F * coeff (Finsupp.single j 1) (c i) := by
  classical
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have hord : ∀ d : σ →₀ ℕ, ((Finsupp.degree d : ℕ) : ℕ∞) ≤ (d.prod fun s e => c s ^ e).order := by
    intro d
    unfold Finsupp.prod
    refine le_trans ?_ (le_order_prod _ _)
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact Finset.sum_le_sum (fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hc s))
  have hP0 : ∀ d : σ →₀ ℕ, d ≠ 0 → constantCoeff (d.prod fun s e => c s ^ e) = 0 := by
    intro d hd
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (hord d)
    have : Finsupp.degree d ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)
    rw [map_zero, Nat.cast_zero]
    exact_mod_cast Nat.pos_of_ne_zero this
  have hP2 : ∀ d : σ →₀ ℕ, 2 ≤ Finsupp.degree d →
      coeff (Finsupp.single j 1) (d.prod fun s e => c s ^ e) = 0 := by
    intro d hd
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (hord d)
    rw [Finsupp.degree_single]
    exact_mod_cast (by omega : 1 < Finsupp.degree d)
  refine ⟨?_, ?_⟩
  · rw [constantCoeff_subst ha, finsum_eq_single _ 0 (fun d hd => by rw [hP0 d hd, smul_zero])]
    simp [coeff_zero_eq_constantCoeff_apply]
  · rw [coeff_subst ha]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (fun i : σ => Finsupp.single i (1:ℕ))) ?_]
    · rw [Finset.sum_image (fun i _ i' _ h => Finsupp.single_left_injective one_ne_zero h)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
    · intro d hd
      rw [Function.mem_support] at hd
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      by_cases h0 : d = 0
      · exfalso
        apply hd
        subst h0
        simp [coeff_one, Finsupp.single_eq_zero]
      by_cases h2 : 2 ≤ Finsupp.degree d
      · exact absurd (by rw [hP2 d h2, smul_zero]) hd
      have h1 : Finsupp.degree d ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff d).1 h)
      obtain ⟨i, hi⟩ := eq_single_of_degree_eq_one d (by omega)
      exact ⟨i, hi.symm⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
