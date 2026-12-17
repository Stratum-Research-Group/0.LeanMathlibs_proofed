import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem isIntegral_of_isIntegral_normalization {C : Subalgebra k K'} {x : K'} (hx : IsIntegral (normalization C) x) :
    IsIntegral C x := by
  have hle : ∀ y ∈ normalization C, y ∈ integralClosure C K' := fun y hy => isIntegral_of_mem_normalization hy
  let φ : normalization C →+* integralClosure C K' :=
    { toFun := fun y => ⟨(y : K'), hle y y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral (integralClosure C K') x := by
    obtain ⟨p, hm, hp⟩ := hx
    exact ⟨p.map φ, hm.map φ, by rw [eval₂_map]; exact hp⟩
  have hm : x ∈ (⊥ : Subalgebra (integralClosure C K') K') := by
    rw [← integralClosure_idem (R := C) (A := K')]
    exact hx'
  obtain ⟨y, rfl⟩ := Algebra.mem_bot.mp hm
  exact y.2

theorem isIntegral_of_le {C C' : Subalgebra k K'} (h : C ≤ C') {x : K'} (hx : IsIntegral C x) : IsIntegral C' x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [eval₂_map]; exact hp⟩

theorem normalization_mono {C C' : Subalgebra k K'} (h : C ≤ C') : normalization C ≤ normalization C' :=
  Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin (isIntegral_of_le h hx))

theorem normalization_eq_of_le_of_le_normalization {C C' : Subalgebra k K'} (h : C ≤ C') (h' : C' ≤ normalization C) : normalization C' = normalization C :=
  le_antisymm (Algebra.adjoin_le (fun _ hx =>
    Algebra.subset_adjoin (isIntegral_of_isIntegral_normalization (isIntegral_of_le h' hx)))) (normalization_mono h)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def laurentAdjoinWithVariable (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') : Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ {radiusTorsorUnit m₁ m₂ r T, (radiusTorsorUnit m₁ m₂ r T)⁻¹, T})

theorem isFractionField_of_le {A : Subalgebra k K} (hA : IsFractionField A) {T : K'} (hTK : IntermediateField.adjoin K {T} = ⊤)
    {C' : Subalgebra k K'} (hAC : mapToExtensionField A ≤ C') (hT : T ∈ C') : IsFractionField C' := by
  let S : IntermediateField K K' :=
    { carrier := {x | ∃ a ∈ C', ∃ b ∈ C', b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), b * d, mul_mem hb hd, mul_ne_zero hb0 hd0,
          by rw [div_add_div _ _ hb0 hd0]⟩
      algebraMap_mem' := by
        intro f
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA f
        exact ⟨algebraMap K K' a, hAC ⟨a, ha, rfl⟩, algebraMap K K' b, hAC ⟨b, hb, rfl⟩, (_root_.map_ne_zero _).2 hb0,
          by rw [map_div₀]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hTS : T ∈ S := ⟨T, hT, 1, one_mem _, one_ne_zero, by rw [div_one]⟩
  have hle : IntermediateField.adjoin K {T} ≤ S :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hTS)
  intro x
  exact hle (hTK ▸ IntermediateField.mem_top)

variable [FaithfulSMul k K]

theorem normalization_laurentAdjoinWithVariable {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hr : 0 < r)
    (hq : m₁ / m₂ ∈ A) : normalization (laurentAdjoinWithVariable A m₁ m₂ r T) = radiusTorsorChart A m₁ m₂ r T := by
  set C := Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
    {radiusTorsorUnit m₁ m₂ r T, (radiusTorsorUnit m₁ m₂ r T)⁻¹}) with hCdef
  have hCB : C ≤ laurentAdjoinWithVariable A m₁ m₂ r T := by
    apply Algebra.adjoin_mono
    rintro x (hx | hx | hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl hx))
  have huC : radiusTorsorUnit m₁ m₂ r T ∈ C := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hqC : algebraMap K K' (m₁ / m₂) ∈ C := Algebra.subset_adjoin (Or.inl ⟨_, hq, rfl⟩)
  have hTint : IsIntegral C T := by
    set c : C := ⟨radiusTorsorUnit m₁ m₂ r T * algebraMap K K' (m₁ / m₂), mul_mem huC hqC⟩
    refine ⟨X ^ r - Polynomial.C c, monic_X_pow_sub_C c (Nat.pos_iff_ne_zero.1 hr), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    show T ^ r - (radiusTorsorUnit m₁ m₂ r T * algebraMap K K' (m₁ / m₂)) = 0
    rw [radiusTorsorUnit_mul_algebraMap_div h₁ h₂, sub_self]
  have hBn : laurentAdjoinWithVariable A m₁ m₂ r T ≤ normalization C := by
    apply Algebra.adjoin_le
    rintro x (hx | hx | hx | hx)
    · exact le_normalization C (Algebra.subset_adjoin (Or.inl hx))
    · rw [Set.mem_singleton_iff.1 hx] at *; exact le_normalization C huC
    · rw [hx]; exact le_normalization C (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
    · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin hTint
  exact normalization_eq_of_le_of_le_normalization hCB hBn

theorem isNormalAffineChart_radiusTorsorChart (hnf : NormalizationFinite k) {A : Subalgebra k K} (hA : IsNormalAffineChart A) {m₁ m₂ : K} {r : ℕ} {T : K'}
    (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hr : 0 < r) (hq : m₁ / m₂ ∈ A)
    (hTK : IntermediateField.adjoin K {T} = ⊤) : IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r T) := by
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  have heq := normalization_laurentAdjoinWithVariable (T := T) h₁ h₂ hr hq
  have hfg : (laurentAdjoinWithVariable A m₁ m₂ r T).FG := by
    classical
    unfold laurentAdjoinWithVariable
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    refine (hA.1.map _).sup ⟨{radiusTorsorUnit m₁ m₂ r T, (radiusTorsorUnit m₁ m₂ r T)⁻¹, T}, ?_⟩
    simp
  have hfr : IsFractionField (laurentAdjoinWithVariable A m₁ m₂ r T) :=
    isFractionField_of_le hA.2.1 hTK (fun x hx => Algebra.subset_adjoin (Or.inl hx))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
  have h := (hnf hfg hfr).1
  rw [heq] at h
  exact h
end
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem ne_zero_and_div_mem_of_isRadiusTorsorChartData {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {N D : IdealSheaf k K} {A : Subalgebra k K} {m₁ m₂ : K}
    (hMono : ∀ R ∈ V', (∃ m ∈ boundaryMonoid (pullback F.X F.π) R, N R = spanIn R {m}) ∧
      ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, D R = spanIn R {m})
    (hND : ∀ R ∈ V', N R ⊆ D R) (hD : IsRadiusTorsorChartData F.G V' N D A m₁ m₂) {R : Subalgebra k K} (hRA : R ∈ spec A) :
    m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ / m₂ ∈ R ∧ ((1 : K) ∈ pullback F.X F.π R → IsUnitIn R m₁) := by
  have hRV := hD.2.2.1 hRA
  obtain ⟨⟨m, hm, hN⟩, ⟨m', hm', hD'⟩⟩ := hMono R hRV
  have hgen := hD.2.2.2.2.2.2.2 R hRA
  have h₁ := ne_zero_of_spanIn_eq hm.2.1 hN hgen.1
  have h₂ := ne_zero_of_spanIn_eq hm'.2.1 hD' hgen.2
  have hmem : m₁ ∈ spanIn R {m₂} := by
    rw [← hgen.2]; apply hND R hRV; rw [hgen.1]; exact mem_spanIn_self R m₁
  exact ⟨h₁, h₂, div_mem_of_mem_spanIn h₂ hmem, fun h1 => isUnitIn_of_spanIn_eq_of_mem_boundaryMonoid hm h1 hN hgen.1 (le_of_mem_spec hRA hD.2.2.2.1)⟩
end

section
variable {k : Type u} [CommRing k]

theorem isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals (hb : ChartAxioms k) (hnf : NormalizationFinite k) (htr : RadiusTorsorRestrictMemSpecOfMemChart k) {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ}
    (hH : RadiusTorsorHypotheses F W V' N D r) {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K']
    {T : K'} (hT : Transcendental K T) (hTK : IntermediateField.adjoin K {T} = ⊤) :
    ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, IsLocalSubalgebra R' ∧ (∀ x : K', IsIntegral R' x → x ∈ R') ∧
      ∀ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ → R' ∈ spec (radiusTorsorChart A m₁ m₂ r T) → comapBase R' ∈ spec A := by
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  intro R' hR'
  obtain ⟨-, -, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨A, m₁, m₂, hD, hRA⟩ := id hR'
  obtain ⟨h₁, h₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  have hc := isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK (T := T)
  obtain ⟨hloc, hnorm, -⟩ := hb.pt ⟨_, hc, hRA⟩
  exact ⟨hloc, hnorm, htr K j F W V' N D r hH K' T hT hTK R' hR'⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
