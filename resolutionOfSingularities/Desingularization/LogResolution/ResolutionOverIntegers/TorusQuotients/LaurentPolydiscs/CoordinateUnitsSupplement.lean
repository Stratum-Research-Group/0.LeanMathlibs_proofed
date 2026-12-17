import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.CoordinateUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TorusPointEvaluation
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.CoordinateUnitsSupplement
open AddMonoidAlgebra
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K')

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv : Subalgebra k K' := Algebra.adjoin k (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') c) ∪ {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c))⁻¹})

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv_le_laurentSubalgebra : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra
  exact Algebra.adjoin_mono (by intro x hx; exact Or.inl (Or.inl hx))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.exists_algebraMap_eq_of_mem_adjoinWithUniformizerInv : ∀ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c, ∃ f : K, b = algebraMap K K' f := by
  intro b hb
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c ≤ (IsScalarTower.toAlgHom k K K').range := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨s, rfl⟩ | hx)
    · exact ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨((c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) : c.A) : K)⁻¹, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField, map_inv₀]⟩
  obtain ⟨f, hf⟩ := this hb
  exact ⟨f, hf.symm⟩

variable {v} (hv : ∀ i, v i ≠ 0)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalCoordinateUnits : AddMonoidAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c) (Fin l →₀ ℤ) →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c] K' :=
  AddMonoidAlgebra.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c) K' (Fin l →₀ ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.character (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.laurentSubalgebra_le_range_evalCoordinateUnits : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalCoordinateUnits c hv).range.restrictScalars k := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra
  rw [Algebra.adjoin_le_iff]
  have hB : ∀ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c, b ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalCoordinateUnits c hv).range.restrictScalars k := by
    intro b hb
    refine ⟨single 0 ⟨b, hb⟩, ?_⟩
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalCoordinateUnits, lift_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.character, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial_zero]
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rintro x (((⟨s, rfl⟩ | hx) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hB _ (Algebra.subset_adjoin (Or.inl ⟨s, rfl⟩))
  · exact hB _ (Algebra.subset_adjoin (Or.inr hx))
  · refine ⟨single (Finsupp.single i 1) 1, ?_⟩
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalCoordinateUnits, lift_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.character, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits]
  · refine ⟨single (Finsupp.single i (-1)) 1, ?_⟩
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalCoordinateUnits, lift_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.character, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial_neg]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
variable (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.exists_eq_mul_unitMonomial_of_mem_piece (hdeg0 : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hdegv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    {x : K'} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v) (dd : Fin l → ℤ) (hxd : x ∈ G.pc dd) :
    ∃ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c, x = b * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv) (Finsupp.equivFunOnFinite.symm dd) : K') := by
  obtain ⟨P, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.laurentSubalgebra_le_range_evalCoordinateUnits c hv hx
  set d := Finsupp.equivFunOnFinite.symm dd with hd_def
  have hdd : (⇑d : Fin l → ℤ) = dd := by ext i; simp [d]
  have hPx : x = P.coeff.sum (fun J b => (b : K') * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv) J : K')) := by
    rw [← hP]
    rfl
  refine ⟨P.coeff d, (P.coeff d).2, ?_⟩
  have hterm : ∀ J : Fin l →₀ ℤ, ((P.coeff J : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c) : K') * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv) J : K'ˣ) : K') ∈ G.pc ⇑J := by
    intro J
    obtain ⟨f, hf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.exists_algebraMap_eq_of_mem_adjoinWithUniformizerInv c _ (P.coeff J).2
    rw [hf]
    simpa using G.mul _ _ _ _ (hdeg0 f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial_mem_piece hv G hdegv J)
  set y := x - ((P.coeff d : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c) : K') * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv) d : K'ˣ) : K') with hy
  have hy1 : y ∈ G.pc dd := sub_mem hxd (hdd ▸ hterm d)
  have hy2 : y ∈ ⨆ j ∈ {j | j ≠ dd}, G.pc j := by
    have : y = ∑ J ∈ P.coeff.support.erase d,
        ((P.coeff J : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c) : K') * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv) J : K'ˣ) : K') := by
      rw [hy, hPx, Finsupp.sum]
      by_cases hd : d ∈ P.coeff.support
      · rw [← Finset.add_sum_erase _ _ hd]
        ring
      · rw [Finset.erase_eq_of_notMem hd, Finsupp.notMem_support_iff.mp hd]
        simp
    rw [this]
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
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinate_mem_laurentSubalgebra (i : Fin l) : v i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

omit [IsScalarTower k K K'] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.inv_coordinate_mem_laurentSubalgebra (i : Fin l) : (v i)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnitsInSubring : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v)ˣ := fun i =>
  ⟨⟨v i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinate_mem_laurentSubalgebra c i⟩, ⟨(v i)⁻¹, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.inv_coordinate_mem_laurentSubalgebra c i⟩, Subtype.ext (mul_inv_cancel₀ (hv i)),
    Subtype.ext (inv_mul_cancel₀ (hv i))⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.map_eq_map_mul_unitMonomial {F : Type*} [CommRing F] (e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v →+* F) {x : K'} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v)
    {b : K'} (hb : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv (k := k) (K' := K') c) (d : Fin l →₀ ℤ) (hxe : x = b * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv) d : K')) :
    e ⟨x, hx⟩ = e ⟨b, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv_le_laurentSubalgebra c v hb⟩ * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (fun i => Units.map e.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnitsInSubring c hv i)) d : F) := by
  have h1 : Units.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v).val.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnitsInSubring c hv) d) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnits hv) d := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.units_map_unitMonomial]
    congr 1
  have h2 : (⟨x, hx⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v) = ⟨b, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv_le_laurentSubalgebra c v hb⟩ * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnitsInSubring c hv) d : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v)ˣ) :
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v) := by
    apply Subtype.ext
    show x = b * (((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnitsInSubring c hv) d : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v) : K')
    rw [hxe, ← h1]
    rfl
  rw [h2, map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.units_map_unitMonomial]
  rfl

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.CoordinateUnitsSupplement
