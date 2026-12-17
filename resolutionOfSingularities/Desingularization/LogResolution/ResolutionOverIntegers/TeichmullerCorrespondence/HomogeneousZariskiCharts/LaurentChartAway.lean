import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorsorLaurentChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_mul {R : Subalgebra Λ K} {f g : K} (hf : IsUnitIn R f) (hg : IsUnitIn R g) : IsUnitIn R (f * g) :=
  ⟨mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, by rw [mul_inv]; exact mul_mem hf.2.2 hg.2.2⟩

theorem isUnitIn_pow {R : Subalgebra Λ K} {f : K} (hf : IsUnitIn R f) (n : ℕ) : IsUnitIn R (f ^ n) :=
  ⟨pow_mem hf.1 n, pow_ne_zero n hf.2.1, by rw [← inv_pow]; exact pow_mem hf.2.2 n⟩

theorem le_away (A : Subalgebra Λ K) (f : K) : A ≤ away A f := fun _ h => Algebra.subset_adjoin (Or.inl h)

theorem inv_mem_away (A : Subalgebra Λ K) (f : K) : f⁻¹ ∈ away A f :=
  Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))

theorem away_le {A S : Subalgebra Λ K} {f : K} (hA : A ≤ S) (hf : f⁻¹ ∈ S) : away A f ≤ S := by
  unfold away
  rw [Algebra.adjoin_le_iff]
  rintro y (hy | hy)
  · exact hA hy
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hf

theorem away_comm (A : Subalgebra Λ K) (f g : K) : away (away A f) g = away (away A g) f := by
  apply le_antisymm
  · exact away_le (away_le ((le_away A g).trans (le_away _ f)) (inv_mem_away _ f))
      (le_away _ f (inv_mem_away A g))
  · exact away_le (away_le ((le_away A f).trans (le_away _ g)) (inv_mem_away _ g))
      (le_away _ g (inv_mem_away A f))

theorem div_mem_of_mem_spec {jj r : ℕ} {G : TorusGrading Λ K jj} {X : PointSpace Λ K} {π : IdealSheaf Λ K} {E : Fin r → Subalgebra Λ K}
    {α : Fin r → ℕ} {B B' : Subalgebra Λ K} {x x' : Fin r → K} (h : IsLocalEquationChart G X π E α B x)
    (h' : IsLocalEquationChart G X π E α B' x') {S : Subalgebra Λ K} (hS : S ∈ spec B) (hS' : S ∈ spec B') (i : Fin r) :
    x i / x' i ∈ S := by
  obtain ⟨-, -, -, hx, -, hl⟩ := h
  obtain ⟨-, -, -, hx', -, hl'⟩ := h'
  by_cases hE : S ≤ E i
  · have e1 := (hl S hS i).1 hE
    have e2 := (hl' S hS' i).1 hE
    have hm : x i ∈ spanIn S {x' i} := by
      rw [e2, ← e1]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self (hx' i).2.1, mul_one]
    exact c.2
  · have u1 := (hl S hS i).2 hE
    have u2 := (hl' S hS' i).2 hE
    rw [div_eq_mul_inv]
    exact mul_mem u1.1 u2.2.2

theorem div_mem_of_spec_subset [FaithfulSMul Λ K] (hb : ChartAxioms Λ) {jj r : ℕ} {G : TorusGrading Λ K jj} {X : PointSpace Λ K}
    {π : IdealSheaf Λ K} {E : Fin r → Subalgebra Λ K} {α : Fin r → ℕ} {B B' : Subalgebra Λ K} {x x' : Fin r → K}
    (h : IsLocalEquationChart G X π E α B x) (h' : IsLocalEquationChart G X π E α B' x') {W : Subalgebra Λ K} (hW : spec W ⊆ spec B)
    (hW' : spec W ⊆ spec B') (i : Fin r) : x i / x' i ∈ W :=
  hb.mem_local.2 fun S hS => div_mem_of_mem_spec h h' (hW hS) (hW' hS) i

theorem mem_spec_of_le_away [FaithfulSMul Λ K] (hb : ChartAxioms Λ) {P Q R : Subalgebra Λ K} {g : K} (hR : R ∈ spec P)
    (hQR : Q ≤ R) (hg : g ∈ Q) (hgu : IsUnitIn R g) (hPQ : P ≤ away Q g) : R ∈ spec Q := by
  obtain ⟨hloc, -, hfr⟩ := hb.spec_iff.1 hR
  refine hb.spec_iff.2 ⟨hloc, hQR, fun y hy => ?_⟩
  obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hfr y hy
  obtain ⟨n, hn⟩ := (hb.mem_away hg hgu.2.1).1 (hPQ ha)
  obtain ⟨m, hm⟩ := (hb.mem_away hg hgu.2.1).1 (hPQ hc)
  refine ⟨g ^ m * (g ^ n * a), mul_mem (pow_mem hg m) hn, g ^ n * (g ^ m * c), mul_mem (pow_mem hg n) hm,
    ?_, ?_⟩
  · have e : g ^ n * (g ^ m * c) = g ^ n * g ^ m * c := by ring
    rw [e]
    exact isUnitIn_mul (isUnitIn_mul (isUnitIn_pow hgu n) (isUnitIn_pow hgu m)) hcu
  · have e1 : g ^ m * (g ^ n * a) = (g ^ n * g ^ m) * a := by ring
    have e2 : g ^ n * (g ^ m * c) = (g ^ n * g ^ m) * c := by ring
    rw [e1, e2, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hgu.2.1) (pow_ne_zero _ hgu.2.1))]
end

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

theorem laurentChart_le {r : ℕ} {W : Subalgebra Λ K₁} {z : Fin r → K₂} {S : Subalgebra Λ K₂}
    (hW : ∀ b ∈ W, algebraMap K₁ K₂ b ∈ S) (hz : ∀ i, z i ∈ S) (hz' : ∀ i, (z i)⁻¹ ∈ S) :
    laurentChart W z ≤ S := by
  unfold laurentChart
  rw [Algebra.adjoin_le_iff]
  rintro y ((⟨b, hb, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hW b hb
  · exact hz i
  · exact hz' i

theorem laurentChart_mono {r : ℕ} {W W' : Subalgebra Λ K₁} (h : W ≤ W') (z : Fin r → K₂) :
    laurentChart W z ≤ laurentChart W' z :=
  laurentChart_le (fun _ hb => algebraMap_mem_laurentChart z (h hb)) (mem_laurentChart W' z) (inv_mem_laurentChart W' z)

theorem laurentChart_away {r : ℕ} (W : Subalgebra Λ K₁) (z : Fin r → K₂) (f : K₁) :
    laurentChart (away W f) z = away (laurentChart W z) (algebraMap K₁ K₂ f) := by
  apply le_antisymm
  · refine laurentChart_le (fun b hb => ?_) (fun i => le_away _ _ (mem_laurentChart W z i))
      (fun i => le_away _ _ (inv_mem_laurentChart W z i))
    have : away W f ≤ (away (laurentChart W z) (algebraMap K₁ K₂ f)).comap (IsScalarTower.toAlgHom Λ K₁ K₂) := by
      refine away_le (fun b hb => le_away _ _ (algebraMap_mem_laurentChart z hb)) ?_
      show algebraMap K₁ K₂ f⁻¹ ∈ away (laurentChart W z) (algebraMap K₁ K₂ f)
      rw [map_inv₀]
      exact inv_mem_away _ _
    exact this hb
  · refine away_le (laurentChart_mono (le_away W f) z) ?_
    rw [← map_inv₀]
    exact algebraMap_mem_laurentChart z (inv_mem_away W f)

theorem laurentChart_torusFiberCoords_le {r : ℕ} {W : Subalgebra Λ K₁} {x y : Fin r → K₁} (lam : Fin r → K₂)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hu : ∀ i, x i / y i ∈ W) (hu' : ∀ i, y i / x i ∈ W) :
    laurentChart W (torusFiberCoords x lam) ≤ laurentChart W (torusFiberCoords y lam) := by
  have e : ∀ i, torusFiberCoords x lam i = torusFiberCoords y lam i * algebraMap K₁ K₂ (y i / x i) := by
    intro i
    have hx' : algebraMap K₁ K₂ (x i) ≠ 0 := (map_ne_zero _).2 (hx i)
    have hy' : algebraMap K₁ K₂ (y i) ≠ 0 := (map_ne_zero _).2 (hy i)
    simp only [torusFiberCoords, map_div₀]
    field_simp
  refine laurentChart_le (fun b hb => algebraMap_mem_laurentChart _ hb) (fun i => ?_) (fun i => ?_)
  · rw [e i]
    exact mul_mem (mem_laurentChart _ _ i) (algebraMap_mem_laurentChart _ (hu' i))
  · rw [e i, mul_inv, ← map_inv₀, inv_div]
    exact mul_mem (inv_mem_laurentChart _ _ i) (algebraMap_mem_laurentChart _ (hu i))

theorem laurentChart_torusFiberCoords_eq {r : ℕ} {W : Subalgebra Λ K₁} {x y : Fin r → K₁} (lam : Fin r → K₂)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hu : ∀ i, x i / y i ∈ W) (hu' : ∀ i, y i / x i ∈ W) :
    laurentChart W (torusFiberCoords x lam) = laurentChart W (torusFiberCoords y lam) :=
  le_antisymm (laurentChart_torusFiberCoords_le lam hx hy hu hu') (laurentChart_torusFiberCoords_le lam hy hx hu' hu)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
