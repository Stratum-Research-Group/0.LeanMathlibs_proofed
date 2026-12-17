import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootTorsorChartExtension
open MvPolynomial TensorProduct

universe u

section

variable {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootSubstitution (k : Fin n) (r0 : ℕ) : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin (n + 1)) ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (fun i => if i = k then X (Fin.castSucc k) ^ r0 * X (Fin.last n) else X (Fin.castSucc i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.ChartRing (_C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : Type u := S

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.instCommRingChartRing (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : CommRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.ChartRing C) := inferInstanceAs (CommRing S)

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.instAlgebraChartRing (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) :
    Algebra (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.ChartRing C) := C.τ.toAlgebra

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing (_k : Fin n) (_r0 : ℕ) : Type := MvPolynomial (Fin (n + 1)) ℤ

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.instCommRingRootPolynomialRing (k : Fin n) (r0 : ℕ) : CommRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing k r0) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin (n + 1)) ℤ))

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.instAlgebraRootPolynomialRing (k : Fin n) (r0 : ℕ) :
    Algebra (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing k r0) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootSubstitution k r0).toAlgebra

variable (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (k : Fin n) (r0 : ℕ)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootTensor : Type u := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing k r0 ⊗[MvPolynomial (Fin n) ℤ] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.ChartRing C

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.lastVariable : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootTensor C k r0 :=
  algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing k r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootTensor C k r0) (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing : Type u := Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.lastVariable C k r0)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap : MvPolynomial (Fin (n + 1)) ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing C k r0 := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing k r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing C k r0)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.toRootChartRing : S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing C k r0 :=
  (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootTensor C k r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing C k r0)).comp
    ((Algebra.TensorProduct.includeRight : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.ChartRing C →ₐ[MvPolynomial (Fin n) ℤ] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootTensor C k r0).toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap_formallyEtale (hC : C.τ.FormallyEtale) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap C k r0).FormallyEtale := by
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.ChartRing C) := hC
  show (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing k r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing C k r0)).FormallyEtale
  rw [RingHom.formallyEtale_algebraMap]
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap_essFiniteType (hC : C.τ.EssFiniteType) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap C k r0).EssFiniteType := by
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.ChartRing C) := hC
  show (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootPolynomialRing k r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing C k r0)).EssFiniteType
  rw [RingHom.essFiniteType_algebraMap]
  infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents : Fin (n + 1) → ℕ :=
  Fin.snoc (fun i : Fin n => if i = k then r0 * C.α i else C.α i) 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents_castSucc (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents C k r0 (Fin.castSucc i) = if i = k then r0 * C.α i else C.α i := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents_last : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents C k r0 (Fin.last n) = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChart (hC : C.τ.FormallyEtale) (hC' : C.τ.EssFiniteType) (h1 : 1 ≤ r0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (n + 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootChartRing C k r0) where
  xs := C.xs.map Fin.castSuccEmb
  τ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap C k r0
  etale := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap_formallyEtale C k r0 hC
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap_essFiniteType C k r0 hC'
  α := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents C k r0
  α_pos := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simp only [Fin.coe_castSuccEmb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents_castSucc]
    split_ifs with h
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := C.α_pos i hi; omega))
    · exact C.α_pos i hi
  α_zero := by
    intro j hj
    refine Fin.lastCases (fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents_last C k r0) (fun i hi => ?_) j hj
    have : i ∉ C.xs := fun h => hi (Finset.mem_map.mpr ⟨i, h, rfl⟩)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootExponents_castSucc, C.α_zero i this]
    simp
  g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.toRootChartRing C k r0 C.g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap C k r0 (X (Fin.last n)) ^ C.α k

section
variable (hC : C.τ.FormallyEtale) (hC' : C.τ.EssFiniteType) (h1 : 1 ≤ r0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChart_coord (j : Fin (n + 1)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChart C k r0 hC hC' h1).coord j = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.rootChartMap C k r0 (X j) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorChartExtension.RootTorsorChartExtension
