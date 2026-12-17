import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MatchedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductBaseSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
  {zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X}
  {zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

variable (ι zc I lam X f z) in
noncomputable def localizedBaseSubalgebra : Subalgebra Λ K₃ :=
  Algebra.adjoin Λ ((fun a : zc.A => ι (a : K)) '' Set.univ ∪ {x | ∃ i ∈ I, x = algebraMapFamily K₃ lam i ∨ x = (algebraMapFamily K₃ lam i)⁻¹} ∪
    {x | ∃ i ∉ I, x = algebraMapFamily K₃ X i ∨ x = (algebraMapFamily K₃ X i)⁻¹} ∪ Set.range (fiberCoords K₂ f z))

theorem map_mem_localizedBaseSubalgebra {x : K} (hx : x ∈ zc.A) : ι x ∈ localizedBaseSubalgebra X ι zc f z I lam :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨x, hx⟩, trivial, rfl⟩)))

theorem lam_and_inv_mem_localizedBaseSubalgebra {i : Fin r} (hi : i ∈ I) :
    algebraMapFamily K₃ lam i ∈ localizedBaseSubalgebra X ι zc f z I lam ∧ (algebraMapFamily K₃ lam i)⁻¹ ∈ localizedBaseSubalgebra X ι zc f z I lam :=
  ⟨Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, hi, Or.inl rfl⟩))),
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, hi, Or.inr rfl⟩)))⟩

theorem X_and_inv_mem_localizedBaseSubalgebra {i : Fin r} (hi : i ∉ I) :
    algebraMapFamily K₃ X i ∈ localizedBaseSubalgebra X ι zc f z I lam ∧ (algebraMapFamily K₃ X i)⁻¹ ∈ localizedBaseSubalgebra X ι zc f z I lam :=
  ⟨Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inl rfl⟩)),
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inr rfl⟩))⟩

theorem fiberCoords_mem_localizedBaseSubalgebra (k) : fiberCoords K₂ f z k ∈ localizedBaseSubalgebra X ι zc f z I lam :=
  Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)

theorem algebraMap_f_mem_localizedBaseSubalgebra (k : Fin (e₁ + e₂)) :
    algebraMap K₂ K₃ (algebraMap K₁ K₂ (f k)) ∈ localizedBaseSubalgebra X ι zc f z I lam := by
  have := fiberCoords_mem_localizedBaseSubalgebra (ι := ι) (zc := zc) (I := I) (lam := lam) (X := X) (f := f) (z := z)
    (finSumFinEquiv (Sum.inl k))
  simpa [fiberCoords] using this

theorem z_mem_localizedBaseSubalgebra (k : Fin (e₃ + e₄)) : z k ∈ localizedBaseSubalgebra X ι zc f z I lam := by
  have := fiberCoords_mem_localizedBaseSubalgebra (ι := ι) (zc := zc) (I := I) (lam := lam) (X := X) (f := f) (z := z)
    (finSumFinEquiv (Sum.inr k))
  simpa [fiberCoords] using this

end

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
  {zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X}
  {zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

theorem algebraMap_mem_of_mem (hA₃ : zh.A = awayMixedLaurentExtension zc₂.A h₂ z) {x : K₂} (hx : x ∈ zc₂.A) : algebraMap K₂ K₃ x ∈ zh.A := by
  rw [hA₃]; exact algebraMap_mem_awayMixedLaurentExtension z (HomogeneousOutside.le_adjoinInverse _ _ hx)

theorem algebraMap_algebraMap_mem_of_mem_adjoinInverse (hA₂ : zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹}))
    (hA₃ : zh.A = awayMixedLaurentExtension zc₂.A h₂ z) {x : K₁} (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) :
    algebraMap K₂ K₃ (algebraMap K₁ K₂ x) ∈ zh.A := by
  refine algebraMap_mem_of_mem hA₃ ?_
  rw [hA₂]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))

theorem lam_and_inv_mem_of_adjoin_eq (hA₂ : zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹})) {i : Fin r} (hi : i ∈ I) :
    lam i ∈ zc₂.A ∧ (lam i)⁻¹ ∈ zc₂.A := by
  rw [hA₂]
  exact ⟨Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inl rfl⟩)),
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inr rfl⟩))⟩

theorem X_and_inv_mem_of_adjoin_eq (hA₂ : zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹})) {i : Fin r} (hi : i ∉ I) :
    X i ∈ zc₂.A ∧ (X i)⁻¹ ∈ zc₂.A := by
  rw [hA₂]
  exact ⟨Algebra.subset_adjoin (Or.inr ⟨i, hi, Or.inl rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, hi, Or.inr rfl⟩)⟩

theorem algebraMap_algebraMap_mem_of_mem (hle₁ : zc₁.A ≤ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a)
    (hA₂ : zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹}))
    (hA₃ : zh.A = awayMixedLaurentExtension zc₂.A h₂ z) {x : K₁} (hx : x ∈ zc₁.A) :
    algebraMap K₂ K₃ (algebraMap K₁ K₂ x) ∈ zh.A :=
  algebraMap_algebraMap_mem_of_mem_adjoinInverse hA₂ hA₃ (hle₁ hx)

theorem map_mem_subalgebra_of_mem (hι : ∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x)))
    (hA₁ : zc₁.A = awayMixedLaurentExtension zc.A h f) (hle₁ : zc₁.A ≤ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a)
    (hA₂ : zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹}))
    (hA₃ : zh.A = awayMixedLaurentExtension zc₂.A h₂ z) {x : K} (hx : x ∈ zc.A) : ι x ∈ zh.A := by
  rw [hι]
  refine algebraMap_algebraMap_mem_of_mem hle₁ hA₂ hA₃ ?_
  rw [hA₁]; exact algebraMap_mem_awayMixedLaurentExtension f (HomogeneousOutside.le_adjoinInverse _ _ hx)

theorem fiberCoords_mem_subalgebra (hA₁ : zc₁.A = awayMixedLaurentExtension zc.A h f) (hle₁ : zc₁.A ≤ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a)
    (hA₂ : zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹}))
    (hA₃ : zh.A = awayMixedLaurentExtension zc₂.A h₂ z) (k : Fin (e₁ + e₂ + (e₃ + e₄))) : fiberCoords K₂ f z k ∈ zh.A := by
  unfold fiberCoords
  generalize finSumFinEquiv.symm k = s
  rcases s with j | j
  · simp only [Sum.elim_inl]
    refine algebraMap_algebraMap_mem_of_mem hle₁ hA₂ hA₃ ?_
    rw [hA₁]; exact coord_mem_awayMixedLaurentExtension _ _ f j
  · simp only [Sum.elim_inr]
    rw [hA₃]; exact coord_mem_awayMixedLaurentExtension _ _ z j

end

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
  {zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X}
  {zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

theorem exists_localizedBaseSubalgebra_adjoin_inv_eq (hι : ∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x)))
    (hA₁ : zc₁.A = awayMixedLaurentExtension zc.A h f) (hh : h ∈ zc.A) (hh0 : h ≠ 0) (hf0 : ∀ i, f i ≠ 0)
    (hA₁le : A₁ ≤ zc₁.A) (ha : a ∈ A₁) (ha0 : a ≠ 0) (hle₁ : zc₁.A ≤ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a)
    (hA₂ : zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹}))
    (hA₃ : zh.A = awayMixedLaurentExtension zc₂.A h₂ z) (hh₂ : h₂ ∈ zc₂.A) (hh₂0 : h₂ ≠ 0) (hz0 : ∀ i, z i ≠ 0) :
    ∃ B₀ : Subalgebra Λ K₃, B₀ = Algebra.adjoin Λ ((fun a : zc.A => ι (a : K)) '' Set.univ ∪
        {x | ∃ i ∈ I, x = algebraMapFamily K₃ lam i ∨ x = (algebraMapFamily K₃ lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = algebraMapFamily K₃ X i ∨ x = (algebraMapFamily K₃ X i)⁻¹} ∪
        Set.range (fiberCoords K₂ f z)) ∧
      ∃ h₀ : K₃, h₀ ∈ B₀ ∧ h₀ ≠ 0 ∧ zh.A = Algebra.adjoin Λ ((B₀ : Set K₃) ∪ {h₀⁻¹}) := by
  refine ⟨localizedBaseSubalgebra X ι zc f z I lam, rfl, ?_⟩
  set B := localizedBaseSubalgebra X ι zc f z I lam with hBdef
  let m₂ := IsScalarTower.toAlgHom Λ K₂ K₃
  let m₁ := m₂.comp (IsScalarTower.toAlgHom Λ K₁ K₂)
  have hm₁ : ∀ x : K, m₁ (algebraMap K K₁ x) = ι x := fun x => (hι x).symm
  have hm₂ : ∀ x : K₁, m₂ (algebraMap K₁ K₂ x) = m₁ x := fun _ => rfl
  have hinj₁ : Function.Injective m₁ := m₁.toRingHom.injective
  have hinj₂ : Function.Injective m₂ := m₂.toRingHom.injective
  have hι0 : ι h ≠ 0 := fun e => hh0 (ι.toRingHom.injective (by simpa using e))
  obtain ⟨hu₁0, hu₁B, -, hfinv⟩ := inv_mem_adjoinInverse_mul_prod (B := B) Finset.univ
    (fun i : Fin e₁ => m₁ (f (Fin.castAdd e₂ i))) (map_mem_localizedBaseSubalgebra hh) hι0 (fun i _ => algebraMap_f_mem_localizedBaseSubalgebra _)
    (fun i _ => fun e => hf0 _ (hinj₁ (by rw [e, map_zero])))
  set u₁ := ι h * ∏ i : Fin e₁, m₁ (f (Fin.castAdd e₂ i)) with hu₁
  have hhinv : (ι h)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse B u₁ :=
    inv_mem_adjoinInverse_of_mul_eq (prod_mem fun i _ => algebraMap_f_mem_localizedBaseSubalgebra _) rfl hu₁0
  have hZ1 : ∀ x ∈ zc₁.A, m₁ x ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse B u₁ := by
    rw [hA₁]
    exact map_mem_of_mem_awayMixedLaurentExtension m₁ ι hm₁ (fun x hx => HomogeneousOutside.le_adjoinInverse B _ (map_mem_localizedBaseSubalgebra hx)) hhinv
      (fun i => HomogeneousOutside.le_adjoinInverse B _ (algebraMap_f_mem_localizedBaseSubalgebra i)) (fun i => hfinv i (Finset.mem_univ _))
  have hma0 : m₁ a ≠ 0 := fun e => ha0 (hinj₁ (by rw [e, map_zero]))
  obtain ⟨a', ha'B, ha'0, hle₁₂, hainv, n, hn⟩ := exists_inv_mem_adjoinInverse_mul hu₁B hu₁0 (hZ1 a (hA₁le ha)) hma0
  have hB1 : ∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a, m₁ x ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse B (u₁ * a') :=
    map_mem_of_mem_adjoinInverse m₁ (fun x hx => hle₁₂ (hZ1 x (hA₁le hx))) hainv
  have hZ2 : ∀ x ∈ zc₂.A, m₂ x ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse B (u₁ * a') := by
    rw [hA₂]
    exact map_mem_of_mem_adjoin_torsorCoords m₂ m₁ hm₂ hB1
      (fun i hi => ⟨HomogeneousOutside.le_adjoinInverse B _ (lam_and_inv_mem_localizedBaseSubalgebra hi).1, HomogeneousOutside.le_adjoinInverse B _ (lam_and_inv_mem_localizedBaseSubalgebra hi).2⟩)
      (fun i hi => ⟨HomogeneousOutside.le_adjoinInverse B _ (X_and_inv_mem_localizedBaseSubalgebra hi).1, HomogeneousOutside.le_adjoinInverse B _ (X_and_inv_mem_localizedBaseSubalgebra hi).2⟩)
  have hmh0 : m₂ h₂ ≠ 0 := fun e => hh₂0 (hinj₂ (by rw [e, map_zero]))
  obtain ⟨h₂', hh₂'B, hh₂'0, hle₂₃, hh₂inv, k, hk⟩ :=
    exists_inv_mem_adjoinInverse_mul (mul_mem hu₁B ha'B) (mul_ne_zero hu₁0 ha'0) (hZ2 h₂ hh₂) hmh0
  obtain ⟨hu₃0, hu₃B, hle₃, hzinv⟩ := inv_mem_adjoinInverse_mul_prod (B := B) Finset.univ (fun i : Fin e₃ => z (Fin.castAdd e₄ i))
    (mul_mem (mul_mem hu₁B ha'B) hh₂'B) (mul_ne_zero (mul_ne_zero hu₁0 ha'0) hh₂'0)
    (fun i _ => z_mem_localizedBaseSubalgebra _) (fun i _ => hz0 _)
  refine ⟨_, hu₃B, hu₃0, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [hA₃] at hx
    exact map_mem_of_mem_awayMixedLaurentExtension (AlgHom.id Λ K₃) m₂ (fun _ => rfl)
      (fun y hy => hle₃ (hle₂₃ (hZ2 y hy))) (hle₃ hh₂inv) (fun i => HomogeneousOutside.le_adjoinInverse B _ (z_mem_localizedBaseSubalgebra i))
      (fun i => hzinv i (Finset.mem_univ _)) x hx
  · have hBle : B ≤ zh.A := by
      refine Algebra.adjoin_le ?_
      rintro x (((⟨⟨y, hy⟩, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨j, rfl⟩)
      · exact map_mem_subalgebra_of_mem hι hA₁ hle₁ hA₂ hA₃ hy
      · exact algebraMap_mem_of_mem hA₃ (lam_and_inv_mem_of_adjoin_eq hA₂ hi).1
      · show (algebraMap K₂ K₃ (lam i))⁻¹ ∈ zh.A
        rw [← map_inv₀]; exact algebraMap_mem_of_mem hA₃ (lam_and_inv_mem_of_adjoin_eq hA₂ hi).2
      · exact algebraMap_mem_of_mem hA₃ (X_and_inv_mem_of_adjoin_eq hA₂ hi).1
      · show (algebraMap K₂ K₃ (X i))⁻¹ ∈ zh.A
        rw [← map_inv₀]; exact algebraMap_mem_of_mem hA₃ (X_and_inv_mem_of_adjoin_eq hA₂ hi).2
      · exact fiberCoords_mem_subalgebra hA₁ hle₁ hA₂ hA₃ j
    have hhi : (ι h)⁻¹ ∈ zh.A := by
      rw [hι, ← map_inv₀, ← map_inv₀, ← map_inv₀]
      refine algebraMap_algebraMap_mem_of_mem hle₁ hA₂ hA₃ ?_
      rw [hA₁]; exact algebraMap_mem_awayMixedLaurentExtension f (HomogeneousOutside.inv_mem_adjoinInverse _ _)
    have hfi : ∀ i : Fin e₁, (m₁ (f (Fin.castAdd e₂ i)))⁻¹ ∈ zh.A := fun i => by
      show (algebraMap K₂ K₃ (algebraMap K₁ K₂ (f (Fin.castAdd e₂ i))))⁻¹ ∈ zh.A
      rw [← map_inv₀, ← map_inv₀]
      refine algebraMap_algebraMap_mem_of_mem hle₁ hA₂ hA₃ ?_
      rw [hA₁]; exact inv_coord_mem_awayMixedLaurentExtension _ _ f i
    have hu₁i : u₁⁻¹ ∈ zh.A := inv_mul_mem hhi (inv_prod_mem _ _ fun i _ => hfi i)
    have hai : (m₁ a)⁻¹ ∈ zh.A := by
      show (algebraMap K₂ K₃ (algebraMap K₁ K₂ a))⁻¹ ∈ zh.A
      rw [← map_inv₀, ← map_inv₀]
      exact algebraMap_algebraMap_mem_of_mem_adjoinInverse hA₂ hA₃ (HomogeneousOutside.inv_mem_adjoinInverse _ _)
    have ha'i : a'⁻¹ ∈ zh.A := by rw [hn]; exact inv_pow_mul_mem n hu₁i hai
    have hh₂i : (m₂ h₂)⁻¹ ∈ zh.A := by
      show (algebraMap K₂ K₃ h₂)⁻¹ ∈ zh.A
      rw [← map_inv₀, hA₃]; exact algebraMap_mem_awayMixedLaurentExtension z (HomogeneousOutside.inv_mem_adjoinInverse _ _)
    have hh₂'i : h₂'⁻¹ ∈ zh.A := by rw [hk]; exact inv_pow_mul_mem k (inv_mul_mem hu₁i ha'i) hh₂i
    have hzi : ∀ i : Fin e₃, (z (Fin.castAdd e₄ i))⁻¹ ∈ zh.A := fun i => by
      rw [hA₃]; exact inv_coord_mem_awayMixedLaurentExtension _ _ z i
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hBle hx
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact inv_mul_mem (inv_mul_mem (inv_mul_mem hu₁i ha'i) hh₂'i) (inv_prod_mem _ _ fun i _ => hzi i)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates
