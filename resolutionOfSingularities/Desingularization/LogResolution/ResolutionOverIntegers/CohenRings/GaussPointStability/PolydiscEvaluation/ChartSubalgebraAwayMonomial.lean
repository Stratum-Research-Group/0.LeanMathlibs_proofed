import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.CoordinateUnits
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin (unitMonomial unitMonomial_add unitMonomial_zero unitMonomial_single unitMonomial_neg character units_map_unitMonomial unitMonomial_mul zpow_mem_piece
  unitMonomial_mem_piece coordinateUnits)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K')

noncomputable def chartSubalgebraAwayMonomial : Subalgebra k K' := Algebra.adjoin k (Set.range (toExtensionField (K' := K') c) ∪ {(toExtensionField (K' := K') c (boundaryMonomial c))⁻¹})

theorem chartSubalgebraAwayMonomial_le_laurentSubalgebra : chartSubalgebraAwayMonomial (k := k) (K' := K') c ≤ laurentSubalgebra (k := k) c v := by
  unfold chartSubalgebraAwayMonomial laurentSubalgebra
  exact Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl hx))

theorem exists_algebraMap_eq_of_mem_chartSubalgebraAwayMonomial : ∀ b ∈ chartSubalgebraAwayMonomial (k := k) (K' := K') c, ∃ f : K, b = algebraMap K K' f := by
  intro b hb
  have hle : chartSubalgebraAwayMonomial (k := k) (K' := K') c ≤ (IsScalarTower.toAlgHom k K K').range := by
    unfold chartSubalgebraAwayMonomial
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨s, rfl⟩ | hx)
    · exact ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨((boundaryMonomial c : c.A) : K)⁻¹, by simp [toExtensionField, map_inv₀]⟩
  obtain ⟨f, hf⟩ := hle hb
  exact ⟨f, hf.symm⟩

variable {v} (hv : ∀ i, v i ≠ 0)

noncomputable def laurentEval : AddMonoidAlgebra (chartSubalgebraAwayMonomial (k := k) (K' := K') c) (Fin l →₀ ℤ) →ₐ[chartSubalgebraAwayMonomial (k := k) (K' := K') c] K' :=
  AddMonoidAlgebra.lift (chartSubalgebraAwayMonomial (k := k) (K' := K') c) K' (Fin l →₀ ℤ) (character (coordinateUnits hv))

theorem laurentSubalgebra_le_range_laurentEval : laurentSubalgebra (k := k) c v ≤ (laurentEval c hv).range.restrictScalars k := by
  unfold laurentSubalgebra
  rw [Algebra.adjoin_le_iff]
  have hB : ∀ b ∈ chartSubalgebraAwayMonomial (k := k) (K' := K') c, b ∈ (laurentEval c hv).range.restrictScalars k := by
    intro b hb
    refine ⟨single 0 ⟨b, hb⟩, ?_⟩
    simp [laurentEval, lift_single, character, unitMonomial_zero]
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rintro x (((⟨s, rfl⟩ | hx) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hB _ (Algebra.subset_adjoin (Or.inl ⟨s, rfl⟩))
  · exact hB _ (Algebra.subset_adjoin (Or.inr hx))
  · refine ⟨single (Finsupp.single i 1) 1, ?_⟩
    simp [laurentEval, lift_single, character, unitMonomial_single, coordinateUnits]
  · refine ⟨single (Finsupp.single i (-1)) 1, ?_⟩
    simp [laurentEval, lift_single, character, unitMonomial_single, coordinateUnits, unitMonomial_neg]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
variable (G : TorusGrading k K' l)

theorem exists_eq_mul_unitMonomial_of_mem_piece (hdeg0 : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hdegv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    {x : K'} (hx : x ∈ laurentSubalgebra (k := k) c v) (dd : Fin l → ℤ) (hxd : x ∈ G.pc dd) :
    ∃ b ∈ chartSubalgebraAwayMonomial (k := k) (K' := K') c, x = b * (unitMonomial (coordinateUnits hv) (Finsupp.equivFunOnFinite.symm dd) : K') := by
  obtain ⟨P, hP⟩ := laurentSubalgebra_le_range_laurentEval c hv hx
  set d := Finsupp.equivFunOnFinite.symm dd with hd_def
  have hdd : (⇑d : Fin l → ℤ) = dd := by ext i; simp [d]
  have hPx : x = P.coeff.sum (fun J b => (b : K') * (unitMonomial (coordinateUnits hv) J : K')) := by
    rw [← hP]
    rfl
  refine ⟨P.coeff d, (P.coeff d).2, ?_⟩
  have hterm : ∀ J : Fin l →₀ ℤ, ((P.coeff J : chartSubalgebraAwayMonomial (k := k) (K' := K') c) : K') * ((unitMonomial (coordinateUnits hv) J : K'ˣ) : K') ∈ G.pc ⇑J := by
    intro J
    obtain ⟨f, hf⟩ := exists_algebraMap_eq_of_mem_chartSubalgebraAwayMonomial c _ (P.coeff J).2
    rw [hf]
    simpa using G.mul _ _ _ _ (hdeg0 f) (unitMonomial_mem_piece hv G hdegv J)
  set y := x - ((P.coeff d : chartSubalgebraAwayMonomial (k := k) (K' := K') c) : K') * ((unitMonomial (coordinateUnits hv) d : K'ˣ) : K') with hy
  have hy1 : y ∈ G.pc dd := sub_mem hxd (hdd ▸ hterm d)
  have hy2 : y ∈ ⨆ j ∈ {j | j ≠ dd}, G.pc j := by
    have hsum : y = ∑ J ∈ P.coeff.support.erase d,
        ((P.coeff J : chartSubalgebraAwayMonomial (k := k) (K' := K') c) : K') * ((unitMonomial (coordinateUnits hv) J : K'ˣ) : K') := by
      rw [hy, hPx, Finsupp.sum]
      by_cases hd : d ∈ P.coeff.support
      · rw [← Finset.add_sum_erase _ _ hd]
        ring
      · rw [Finset.erase_eq_of_notMem hd, Finsupp.notMem_support_iff.mp hd]
        simp
    rw [hsum]
    refine Submodule.sum_mem _ fun J hJ => ?_
    have hne : (⇑J : Fin l → ℤ) ≠ dd := by
      intro h
      apply Finset.ne_of_mem_erase hJ
      ext i
      rw [← hdd] at h
      exact congrFun h i
    exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ dd}) => G.pc j) (⇑J) hne) (hterm J)
  have hdis := G.indep.disjoint_biSup (x := dd) (y := {j | j ≠ dd}) (by simp)
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis y hy1 hy2)

omit [IsScalarTower k K K'] in
theorem var_mem_laurentSubalgebra (i : Fin l) : v i ∈ laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

omit [IsScalarTower k K K'] in
theorem inv_var_mem_laurentSubalgebra (i : Fin l) : (v i)⁻¹ ∈ laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def varUnits : Fin l → (laurentSubalgebra (k := k) c v)ˣ := fun i =>
  ⟨⟨v i, var_mem_laurentSubalgebra c i⟩, ⟨(v i)⁻¹, inv_var_mem_laurentSubalgebra c i⟩, Subtype.ext (mul_inv_cancel₀ (hv i)),
    Subtype.ext (inv_mul_cancel₀ (hv i))⟩

theorem map_mul_unitMonomial {F : Type*} [CommRing F] (e : laurentSubalgebra (k := k) c v →+* F) {x : K'} (hx : x ∈ laurentSubalgebra (k := k) c v)
    {b : K'} (hb : b ∈ chartSubalgebraAwayMonomial (k := k) (K' := K') c) (d : Fin l →₀ ℤ) (hxe : x = b * (unitMonomial (coordinateUnits hv) d : K')) :
    e ⟨x, hx⟩ = e ⟨b, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hb⟩ * (unitMonomial (fun i => Units.map e.toMonoidHom (varUnits c hv i)) d : F) := by
  have h1 : Units.map (laurentSubalgebra (k := k) c v).val.toMonoidHom (unitMonomial (varUnits c hv) d) = unitMonomial (coordinateUnits hv) d := by
    rw [units_map_unitMonomial]
    congr 1
  have h2 : (⟨x, hx⟩ : laurentSubalgebra (k := k) c v) = ⟨b, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hb⟩ * ((unitMonomial (varUnits c hv) d : (laurentSubalgebra (k := k) c v)ˣ) :
      laurentSubalgebra (k := k) c v) := by
    apply Subtype.ext
    show x = b * (((unitMonomial (varUnits c hv) d : (laurentSubalgebra (k := k) c v)ˣ) : laurentSubalgebra (k := k) c v) : K')
    rw [hxe, ← h1]
    rfl
  rw [h2, map_mul, ← units_map_unitMonomial]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
