import Desingularization.LogResolution.StableChartRefinement.ExtensionOverSubalgebraAdjoin
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra k Ω}

theorem extension_apply_eq_of_coe_eq (φ : B →ₐ[k] Ω) (P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph)
    (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (b : B) (hf : (f : Ω) = b) : P f = φ b := by
  rw [hP f (C b) 1 (by rw [map_one, norm_one]) (by rw [map_one, div_one, aevalOverSubalgebra_C]; exact hf), map_one, div_one,
    evalAlongAlgHom_C]

theorem extension_apply_eq_tuple_of_coe_eq (φ : B →ₐ[k] Ω) (P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph)
    (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (i : Fin N) (hf : (f : Ω) = a i) : P f = a i := by
  rw [hP f (X i) 1 (by rw [map_one, norm_one]) (by rw [map_one, div_one, aevalOverSubalgebra_X]; exact hf), map_one, div_one,
    evalAlongAlgHom_X]

theorem coeff_eq_mul_coeff_of_aevalOverSubalgebra_eq_mul {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1) {z : Ω}
    (hz : z ∈ closure (L : Set Ω)) {pg ph : MvPolynomial (Fin N) B} (h : aevalOverSubalgebra B a pg = z * aevalOverSubalgebra B a ph) (d : Fin N →₀ ℕ) :
    ((pg.coeff d : B) : Ω) = z * ((ph.coeff d : B) : Ω) := by
  let ι : B →+* L := (B.val : B →+* Ω).codRestrict L.toSubfield fun b => hBL b b.2
  have hev : ∀ p : MvPolynomial (Fin N) B, eval₂ (L.val : L →+* Ω) a (p.map ι) = aevalOverSubalgebra B a p := fun p => by
    rw [eval₂_map, aevalOverSubalgebra_apply]; rfl
  have key : ∀ c ∈ (L : Set Ω), ‖((pg.coeff d : B) : Ω) - c * ((ph.coeff d : B) : Ω)‖ ≤ ‖z - c‖ * ‖aevalOverSubalgebra B a ph‖ := by
    intro c hc
    have h1 := hG.2 (pg.map ι - C (⟨c, hc⟩ : L) * ph.map ι) d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
    rw [eval₂_sub, eval₂_mul, eval₂_C, hev, hev, h, AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, coeff_map, coeff_map, ← sub_mul] at h1
    rw [← norm_mul]
    exact NNReal.coe_le_coe.2 h1
  have hcl : IsClosed {c : Ω | ‖((pg.coeff d : B) : Ω) - c * ((ph.coeff d : B) : Ω)‖ ≤ ‖z - c‖ * ‖aevalOverSubalgebra B a ph‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : ‖((pg.coeff d : B) : Ω) - z * ((ph.coeff d : B) : Ω)‖ ≤ ‖z - z‖ * ‖aevalOverSubalgebra B a ph‖ :=
    closure_minimal (t := {c : Ω | ‖((pg.coeff d : B) : Ω) - c * ((ph.coeff d : B) : Ω)‖ ≤ ‖z - c‖ * ‖aevalOverSubalgebra B a ph‖})
      key hcl hz
  rw [sub_self, norm_zero, zero_mul, norm_le_zero_iff] at h2
  exact sub_eq_zero.1 h2

theorem extension_apply_eq_of_mem_closure {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph)
    (M : Subalgebra k Ω) (hBleM : B ≤ M) (φM : M →ₐ[k] Ω) (hM : ∀ f : B, φM (Subalgebra.inclusion hBleM f) = φ f)
    (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (z : M) (hz : (z : Ω) ∈ closure (L : Set Ω))
    (hfz : (f : Ω) = z) : P f = φM z := by
  obtain ⟨pg, ph, hh, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
  rw [hP f pg ph hh hf]
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : aevalOverSubalgebra B a ph ≠ 0 := fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh
  have q0 : evalAlongAlgHom φ a ph ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one ha1 φ hφ hh; rw [h, norm_zero] at this; exact zero_ne_one this
  have hzg : aevalOverSubalgebra B a pg = (z : Ω) * aevalOverSubalgebra B a ph := by
    rw [← hfz, hf, div_mul_cancel₀ _ h0]
  have hc := coeff_eq_mul_coeff_of_aevalOverSubalgebra_eq_mul hBL hG hz hzg
  let ιM : B →+* M := (Subalgebra.inclusion hBleM : B →ₐ[k] M)
  have hmap : pg.map ιM = C z * ph.map ιM := by
    ext d
    rw [coeff_map, coeff_C_mul, coeff_map]
    show ((Subalgebra.inclusion hBleM (pg.coeff d) : M) : Ω) = (z : Ω) * ((Subalgebra.inclusion hBleM (ph.coeff d) : M) : Ω)
    rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion]
    exact hc d
  have hphi : ∀ p : MvPolynomial (Fin N) B, evalAlongAlgHom φ a p = eval₂ (φM : M →+* Ω) a (p.map ιM) := fun p => by
    rw [eval₂_map]
    have : (φM : M →+* Ω).comp ιM = (φ : B →+* Ω) := RingHom.ext fun b => hM b
    rw [this]; rfl
  rw [hphi pg, hmap, eval₂_mul, eval₂_C, ← hphi ph, mul_div_assoc, div_self q0, mul_one]
  rfl

theorem mem_closure_of_mem_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {z : Ω} (hz : z ∈ localHenselization κg (normValuation Ω) C.R) :
    z ∈ closure (L : Set Ω) := by
  rw [LocalHenselization.localHenselization_eq_henselValues] at hz
  refine Desingularization.LogResolution.ThickLocalUniformization.henselValues.henselValues_subset_closure (fun x hx => ?_) L.toSubfield (fun x hx => ?_) hz
  · obtain ⟨g, hg, h, -, h1, rfl⟩ := (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_centerSubring_iff _ _ x).1 hx
    rw [norm_div, show ‖h‖ = 1 from congrArg NNReal.toReal h1, div_one]
    exact_mod_cast C.valuation_le_one hg
  · obtain ⟨g, hg, h, hh, -, rfl⟩ := (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_centerSubring_iff _ _ x).1 hx
    exact L.div_mem (mem_of_mem_centerRing C hg) (mem_of_mem_centerRing C hh)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
