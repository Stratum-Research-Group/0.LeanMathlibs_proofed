import Desingularization.LogResolution.SphericallyCompleteFields.AdditiveSystemDistance
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

variable {p : ℕ} [hp : Fact p.Prime]

theorem totalDegree_map_le {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (G : MvPolynomial (Fin m) R) : (MvPolynomial.map f G).totalDegree ≤ G.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f G)

theorem totalDegree_map_of_injective {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (hf : Function.Injective f) (G : MvPolynomial (Fin m) R) :
    (MvPolynomial.map f G).totalDegree = G.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective G hf]

def mappedEquations {E M1 : Type u} [NormedField E] [NormedField M1] (F : PerfectPBasisTriangularFrame p E) (ψB : F.B →+* M1) :
    Set (MvPolynomial (Fin F.m) M1) :=
  {G | ∃ G₀ : MvPolynomial (Fin F.m) F.B, MvPolynomial.map F.B.subtype G₀ ∈ F.I ∧
    G = MvPolynomial.map ψB G₀}

theorem coeff_mem_fieldRange_of_mem_mappedEquations {E M1 : Type u} [NormedField E] [NormedField M1] (F : PerfectPBasisTriangularFrame p E) (ψB : F.B →+* M1) :
    ∀ G ∈ mappedEquations F ψB, ∀ α, G.coeff α ∈ ψB.fieldRange := by
  rintro G ⟨G₀, -, rfl⟩ α
  rw [MvPolynomial.coeff_map]
  exact ⟨_, rfl⟩

theorem totalDegreeBounded_mappedEquations {E M1 : Type u} [NormedField E] [NormedField M1] (F : PerfectPBasisTriangularFrame p E) (ψB : F.B →+* M1) :
    TotalDegreeBounded (mappedEquations F ψB) := by
  obtain ⟨N, hN⟩ := F.deg
  refine ⟨N, ?_⟩
  rintro G ⟨G₀, hG₀, rfl⟩
  refine (totalDegree_map_le ψB G₀).trans ?_
  rw [← totalDegree_map_of_injective F.B.subtype F.B.subtype_injective G₀]
  exact hN _ hG₀

theorem totalDegreeBounded_map_image_equations {E S : Type u} [NormedField E] [CommRing S] (F : PerfectPBasisTriangularFrame p E) (k : E →+* S) :
    TotalDegreeBounded (MvPolynomial.map k '' F.I) := by
  obtain ⟨N, hN⟩ := F.deg
  refine ⟨N, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact (totalDegree_map_le k G).trans (hN G hG)

theorem map_image_mappedEquations {E M1 S : Type u} [NormedField E] [NormedField M1] [CommRing S] (F : PerfectPBasisTriangularFrame p E)
    (ψB : F.B →+* M1) (h : M1 →+* S) (k : E →+* S) (hc : h.comp ψB = k.comp F.B.subtype) :
    MvPolynomial.map h '' mappedEquations F ψB = MvPolynomial.map k '' F.I := by
  ext G
  constructor
  · rintro ⟨_, ⟨G₀, hG₀, rfl⟩, rfl⟩
    exact ⟨_, hG₀, by rw [MvPolynomial.map_map, MvPolynomial.map_map, hc]⟩
  · rintro ⟨G, hG, rfl⟩
    have hr : G ∈ Set.range (MvPolynomial.map F.B.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc'
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc'
      exact ⟨⟨_, F.rat G hG n⟩, rfl⟩
    obtain ⟨G₀, rfl⟩ := hr
    exact ⟨_, ⟨G₀, hG, rfl⟩, by rw [MvPolynomial.map_map, MvPolynomial.map_map, hc]⟩

theorem isUnit_det_map_of_lowerTriangular {K L : Type u} [Field K] [Field L] {m : ℕ} (φ : K →+* L)
    (M : Matrix (Fin m) (Fin m) K) (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) :
    IsUnit (M.map φ).det :=
  isUnit_det_of_lowerTriangular _ (fun a => by simpa using hd a) (fun a l h => by simp [ht a l h])

theorem isOrthonormalPBasis_sum_elim_empty {S : Type u} [NormedField S] {n : ℕ} (w : Fin n → S) (hw : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim w (Fin.elim0 : Fin 0 → S)) := by
  have := isOrthonormalPBasis_comp_equiv (Equiv.sumEmpty (Fin n) (Fin 0)) w hw
  convert this using 1
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim0

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius
