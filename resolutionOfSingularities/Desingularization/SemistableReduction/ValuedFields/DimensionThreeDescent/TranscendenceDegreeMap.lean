import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.EvaluationHom
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice

variable {p : ℕ} [hp : Fact p.Prime]

theorem transcendenceDegree_map_le {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (G : MvPolynomial (Fin m) R) : (MvPolynomial.map f G).totalDegree ≤ G.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f G)

theorem transcendenceDegree_map_of_injective {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (hf : Function.Injective f) (G : MvPolynomial (Fin m) R) :
    (MvPolynomial.map f G).totalDegree = G.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective G hf]

def primeIdeal {E M1 : Type u} [NormedField E] [NormedField M1] (F : FramedDatum p E) (ψB : F.B →+* M1) :
    Set (MvPolynomial (Fin F.m) M1) :=
  {G | ∃ G₀ : MvPolynomial (Fin F.m) F.B, MvPolynomial.map F.B.subtype G₀ ∈ F.I ∧
    G = MvPolynomial.map ψB G₀}

theorem irreducible_over_rat {E M1 : Type u} [NormedField E] [NormedField M1] (F : FramedDatum p E) (ψB : F.B →+* M1) :
    ∀ G ∈ primeIdeal F ψB, ∀ α, G.coeff α ∈ ψB.fieldRange := by
  rintro G ⟨G₀, -, rfl⟩ α
  rw [MvPolynomial.coeff_map]
  exact ⟨_, rfl⟩

theorem natDegree_of_irreducible {E M1 : Type u} [NormedField E] [NormedField M1] (F : FramedDatum p E) (ψB : F.B →+* M1) :
    BoundedDegree (primeIdeal F ψB) := by
  obtain ⟨N, hN⟩ := F.deg
  refine ⟨N, ?_⟩
  rintro G ⟨G₀, hG₀, rfl⟩
  refine (transcendenceDegree_map_le ψB G₀).trans ?_
  rw [← transcendenceDegree_map_of_injective F.B.subtype F.B.subtype_injective G₀]
  exact hN _ hG₀

theorem degree_image {E S : Type u} [NormedField E] [CommRing S] (F : FramedDatum p E) (k : E →+* S) :
    BoundedDegree (MvPolynomial.map k '' F.I) := by
  obtain ⟨N, hN⟩ := F.deg
  refine ⟨N, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact (transcendenceDegree_map_le k G).trans (hN G hG)

theorem irreducible_map {E M1 S : Type u} [NormedField E] [NormedField M1] [CommRing S] (F : FramedDatum p E)
    (ψB : F.B →+* M1) (h : M1 →+* S) (k : E →+* S) (hc : h.comp ψB = k.comp F.B.subtype) :
    MvPolynomial.map h '' primeIdeal F ψB = MvPolynomial.map k '' F.I := by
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

theorem isUnit_det_of_basis {K L : Type u} [Field K] [Field L] {m : ℕ} (φ : K →+* L)
    (M : Matrix (Fin m) (Fin m) K) (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) :
    IsUnit (M.map φ).det :=
  isUnit_det_of_triangular _ (fun a => by simpa using hd a) (fun a l h => by simp [ht a l h])

theorem isOrthonormalBasis_of_isEmpty {S : Type u} [NormedField S] {n : ℕ} (w : Fin n → S) (hw : IsOrthogonalBasis p w) :
    IsOrthogonalBasis p (Sum.elim w (Fin.elim0 : Fin 0 → S)) := by
  have := isOrthonormalBasis_reindex (Equiv.sumEmpty (Fin n) (Fin 0)) w hw
  convert this using 1
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim0

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice
