import Foliation.AllRanks.Local.Slicing.ValueGroupAndClosure
import Foliation.Statement.RestatedComparisonData

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Polynomial Slicing

section Kappa

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
  {D : UniformizationData k Ω E}

theorem chart_residueField_map_mem_algClosure (C : RationalChart D) (hC : C.IsChart) (g : C.R →ₐ[k] Ω) (L : IntermediateField k Ω)
    (htt : ∀ j, g ⟨C.transcendenceBasis j, hC.isHenselizationAtOrigin.1 _ (hC.transcendenceBasis_mem j)⟩ ∈ relAlgClosure L) {c : E} (hc : c ∈ C.κ) :
    g ⟨c, hC.isHenselizationAtOrigin.1 c hc⟩ ∈ relAlgClosure L := by
  classical
  have hκR : ∀ c ∈ C.κ, c ∈ C.R := hC.isHenselizationAtOrigin.1
  let gT : E → Ω := fun z => if h : z ∈ C.R then g ⟨z, h⟩ else 0
  have gT_of : ∀ z (h : z ∈ C.R), gT z = g ⟨z, h⟩ := fun z h => by simp [gT, h]
  let S : IntermediateField k E :=
    { carrier := {x | x ∈ C.κ ∧ gT x ∈ relAlgClosure L}
      mul_mem' := fun {x y} hx hy => ⟨C.κ.mul_mem hx.1 hy.1, by
        rw [gT_of _ (C.R.mul_mem (hκR _ hx.1) (hκR _ hy.1))]
        have e : (⟨x * y, C.R.mul_mem (hκR _ hx.1) (hκR _ hy.1)⟩ : C.R) = ⟨x, hκR _ hx.1⟩ * ⟨y, hκR _ hy.1⟩ := rfl
        rw [e, _root_.map_mul, ← gT_of, ← gT_of]; exact mul_mem hx.2 hy.2⟩
      add_mem' := fun {x y} hx hy => ⟨C.κ.add_mem hx.1 hy.1, by
        rw [gT_of _ (C.R.add_mem (hκR _ hx.1) (hκR _ hy.1))]
        have e : (⟨x + y, C.R.add_mem (hκR _ hx.1) (hκR _ hy.1)⟩ : C.R) = ⟨x, hκR _ hx.1⟩ + ⟨y, hκR _ hy.1⟩ := rfl
        rw [e, _root_.map_add, ← gT_of, ← gT_of]; exact add_mem hx.2 hy.2⟩
      algebraMap_mem' := fun c => ⟨C.κ.algebraMap_mem c, by
        rw [gT_of _ (C.R.algebraMap_mem c)]
        have e : (⟨algebraMap k E c, C.R.algebraMap_mem c⟩ : C.R) = algebraMap k C.R c := rfl
        rw [e, g.commutes]; exact IntermediateField.algebraMap_mem _ c⟩
      inv_mem' := fun x hx => by
        refine ⟨C.κ.inv_mem hx.1, ?_⟩
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero, gT_of _ C.R.zero_mem]
          have e0 : (⟨0, C.R.zero_mem⟩ : C.R) = 0 := rfl
          rw [e0, _root_.map_zero]; exact zero_mem _
        · have hi := hκR _ (C.κ.inv_mem hx.1)
          have e1 : gT x⁻¹ * gT x = 1 := by
            rw [gT_of x⁻¹ hi, gT_of x (hκR _ hx.1), ← _root_.map_mul]
            have e : (⟨x⁻¹, hi⟩ : C.R) * ⟨x, hκR _ hx.1⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
            rw [e, _root_.map_one]
          have : gT x⁻¹ = (gT x)⁻¹ := eq_inv_of_mul_eq_one_left e1
          rw [this]; exact inv_mem hx.2 }
  obtain ⟨hle, hfd⟩ := hC.κ_fin
  have hF0 : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨j, rfl⟩
      exact ⟨hC.transcendenceBasis_mem j, by rw [gT_of _ (hκR _ (hC.transcendenceBasis_mem j))]; exact htt j⟩)
  set F0 := IntermediateField.adjoin k (Set.range C.transcendenceBasis)
  have halg : IsAlgebraic F0 c := by
    have h1 : IsAlgebraic F0 (⟨c, hc⟩ : IntermediateField.extendScalars hle) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact (isAlgebraic_algHom_iff (IntermediateField.extendScalars hle).val Subtype.val_injective).mpr h1
  obtain ⟨p, hp0, hpc⟩ := halg
  let ι : F0 →+* C.R :=
    { toFun := fun x => ⟨x, hκR _ (hle x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : F0 →+* Ω := g.toRingHom.comp ι
  have hcR := hκR c hc
  have hev : g (p.eval₂ ι ⟨c, hcR⟩) = (p.map φ).eval (g ⟨c, hcR⟩) := by
    rw [Polynomial.eval_map]
    exact Polynomial.hom_eval₂ p ι g.toRingHom ⟨c, hcR⟩
  have hzero : p.eval₂ ι ⟨c, hcR⟩ = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ p ι C.R.val.toRingHom ⟨c, hcR⟩
    rw [ZeroMemClass.coe_zero, ← hpc, Polynomial.aeval_def]
    exact this
  have hq0 : p.map φ ≠ 0 := Polynomial.map_ne_zero hp0
  have hqc : ∀ i, (p.map φ).coeff i ∈ relAlgClosure L := by
    intro i
    rw [Polynomial.coeff_map]
    have hS := (hF0 (p.coeff i).2).2
    rw [gT_of _ (hκR _ (hle (p.coeff i).2))] at hS
    exact hS
  have hroot : (p.map φ).IsRoot (g ⟨c, hcR⟩) := by
    rw [Polynomial.IsRoot, ← hev, hzero, _root_.map_zero]
  have := root_mem_relAlgClosure hq0 hqc hroot
  rwa [Curves.Local.NormalModule.relAlgClosure_idem] at this

end Kappa

end Foliation.AllRanks.Local.Slicing
