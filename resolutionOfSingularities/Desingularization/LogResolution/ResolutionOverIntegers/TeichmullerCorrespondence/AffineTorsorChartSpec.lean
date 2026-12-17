import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AdjoinCoordsNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

namespace JouanolouTrick
section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] {M : ℕ}

theorem affineTorsorCoord_self (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : ∀ i, s i ≠ 0) (a : Fin (M + 1)) :
    affineTorsorCoord s z a a = 1 - ∑ i, affineTorsorCoord s z (a.succAbove i) a * algebraMap K K₁ (s (a.succAbove i) / s a) := by
  have hsum := sum_unitCombination_mul_eq_one s z (hs 0)
  rw [Fin.sum_univ_succAbove _ a] at hsum
  have hsa : algebraMap K K₁ (s a) ≠ 0 := (map_ne_zero _).2 (hs a)
  simp only [affineTorsorCoord, map_div₀]
  rw [← hsum]
  have : ∀ i, unitCombination s z (a.succAbove i) * algebraMap K K₁ (s a) *
      (algebraMap K K₁ (s (a.succAbove i)) / algebraMap K K₁ (s a)) =
      unitCombination s z (a.succAbove i) * algebraMap K K₁ (s (a.succAbove i)) := fun i => by field_simp
  simp only [this]; ring

theorem affineTorsorCoord_eq_mul_div (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : ∀ i, s i ≠ 0) (c a b : Fin (M + 1)) :
    affineTorsorCoord s z c b = affineTorsorCoord s z c a * algebraMap K K₁ (s b / s a) := by
  have hsa : algebraMap K K₁ (s a) ≠ 0 := (map_ne_zero _).2 (hs a)
  simp only [affineTorsorCoord, map_div₀]; field_simp

theorem affineTorsorCoord_mem_adjoinCoords (A : Subalgebra Λ K) (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : ∀ i, s i ≠ 0)
    (a : Fin (M + 1)) (hA : ∀ l, s l / s a ∈ A) (c : Fin (M + 1)) : affineTorsorCoord s z c a ∈ adjoinCoords A (affineTorsorFiberCoords s z a) := by
  have hne : ∀ c, c ≠ a → affineTorsorCoord s z c a ∈ adjoinCoords A (affineTorsorFiberCoords s z a) := by
    intro c hc
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc
    exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  by_cases hc : c = a
  · subst hc
    rw [affineTorsorCoord_self s z hs]
    refine Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.sum_mem _ fun i _ => ?_)
    exact Subalgebra.mul_mem _ (hne _ (Fin.succAbove_ne c i))
      (Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨_, hA _, rfl⟩)))
  · exact hne c hc
end
end JouanolouTrick

theorem affineTorsorChartSpecEqPreimage_of_varietyProperties (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) :
    AffineTorsorChartSpecEqPreimage Λ := by
  intro K _ _ _ jj F Q K₁ _ _ _ _ _ z hz hadj a A hAc hAeq
  classical
  have hs := Q.ne
  have hratio : ∀ (b : Fin (Q.M + 1)) (Ab : Subalgebra Λ K), spec Ab = sectionBasicOpen F.X Q.s b → ∀ l, Q.s l / Q.s b ∈ Ab :=
    fun b Ab hAb l => hB.mem_local.2 fun R hR => by rw [hAb] at hR; exact hR.2 l
  have hwadj : ∀ b, IntermediateField.adjoin K (Set.range (affineTorsorFiberCoords Q.s z b)) = ⊤ := by
    intro b
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (JouanolouTrick.coord_mem_adjoin_affineTorsorFiberCoords Q.s z hs b j)
  have hchart : ∀ b (Ab : Subalgebra Λ K), IsNormalAffineChart Ab → IsNormalAffineChart (JouanolouTrick.adjoinCoords Ab (affineTorsorFiberCoords Q.s z b)) := fun b Ab hAbc =>
    JouanolouTrick.isNormalAffineChart_adjoinCoords hB hAbc _ (affineTorsorCoordsAlgebraicIndependent Λ K K₁ Q.M Q.s z hs hz b) (hwadj b)
  refine ⟨hchart a A hAc, ?_⟩
  ext R₁
  constructor
  · intro h
    refine ⟨⟨a, A, hAc, hAeq, h⟩, fun x hx => CubeExtension.le_of_mem_spec h ?_⟩
    exact Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨x, hx, rfl⟩))
  · rintro ⟨⟨b, Ab, hAbc, hAbeq, hR₁b⟩, hAR₁⟩
    have hR₁loc : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁b).1
    have hAbR₁ : ∀ x ∈ Ab, algebraMap K K₁ x ∈ R₁ := fun x hx => CubeExtension.le_of_mem_spec hR₁b
      (Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨x, hx, rfl⟩)))
    obtain ⟨R, ⟨hRAb, hd⟩, _⟩ := hB.centre (JouanolouTrick.isLocalSubalgebra_comapBase hR₁loc) (JouanolouTrick.le_comapBase_iff.2 hAbR₁)
    have hRX : R ∈ F.X := by rw [hAbeq] at hRAb; exact hRAb.1
    have hAX : spec A ⊆ F.X := by rw [hAeq]; exact fun R h => h.1
    have hRA : R ∈ spec A := JouanolouTrick.mem_spec_of_dominates hB hV F.var hAX hRX hR₁loc hd hAR₁
    rw [hAeq] at hRA
    rw [hAbeq] at hRAb
    let f := algebraMap K K₁ (Q.s b / Q.s a)
    have hf0 : f ≠ 0 := (map_ne_zero _).2 (div_ne_zero (hs b) (hs a))
    have hfR₁ : f ∈ R₁ := hd.1 (hRA.2 b)
    have hfiR₁ : f⁻¹ ∈ R₁ := by
      show (algebraMap K K₁ (Q.s b / Q.s a))⁻¹ ∈ R₁
      rw [← map_inv₀, inv_div]; exact hd.1 (hRAb.2 a)
    let Pa := JouanolouTrick.adjoinCoords A (affineTorsorFiberCoords Q.s z a)
    let Pb := JouanolouTrick.adjoinCoords Ab (affineTorsorFiberCoords Q.s z b)
    have hupA : ∀ x ∈ A, algebraMap K K₁ x ∈ Pa := fun x hx =>
      Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨x, hx, rfl⟩))
    have hfPa : f ∈ Pa := hupA _ (hratio a A hAeq b)
    have hPa_away : Pa ≤ away Pa f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hAb_away : ∀ y ∈ Ab, ∃ n : ℕ, (Q.s b / Q.s a) ^ n * y ∈ A := by
      intro y hy
      have hg : Q.s b / Q.s a ∈ A := hratio a A hAeq b
      have hg0 : Q.s b / Q.s a ≠ 0 := div_ne_zero (hs b) (hs a)
      rw [← hB.mem_away hg hg0, hB.mem_local]
      intro R' hR'
      rw [(hB.away_chart hAc hg hg0).2] at hR'
      obtain ⟨hR'A, hU⟩ := hR'
      rw [hAeq] at hR'A
      have hR'b : R' ∈ spec Ab := by
        rw [hAbeq]
        refine ⟨hR'A.1, fun l => ?_⟩
        have : Q.s l / Q.s b = Q.s l / Q.s a * (Q.s b / Q.s a)⁻¹ := by
          field_simp [hs a, hs b]
        rw [this]; exact R'.mul_mem (hR'A.2 l) hU.2.2
      exact CubeExtension.le_of_mem_spec hR'b hy
    have hPb : Pb ≤ away Pa f := by
      apply Algebra.adjoin_le
      rintro x (hx | ⟨i, rfl⟩)
      · obtain ⟨y, hy, rfl⟩ := JouanolouTrick.mem_mapToExtensionField.1 hx
        obtain ⟨n, hn⟩ := hAb_away y hy
        show algebraMap K K₁ y ∈ away Pa f
        rw [hB.mem_away hfPa hf0]
        refine ⟨n, ?_⟩
        have := hupA _ hn
        rwa [map_mul, map_pow] at this
      · apply hPa_away
        show affineTorsorCoord Q.s z (b.succAbove i) b ∈ Pa
        rw [JouanolouTrick.affineTorsorCoord_eq_mul_div Q.s z hs _ a b]
        exact Subalgebra.mul_mem _ (JouanolouTrick.affineTorsorCoord_mem_adjoinCoords A Q.s z hs a (hratio a A hAeq) _) hfPa
    have hawayR₁ : away Pa f ≤ R₁ := by
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · revert x
        show Pa ≤ R₁
        apply Algebra.adjoin_le
        rintro x (hx | ⟨i, rfl⟩)
        · obtain ⟨y, hy, rfl⟩ := JouanolouTrick.mem_mapToExtensionField.1 hx; exact hAR₁ y hy
        · show affineTorsorCoord Q.s z (a.succAbove i) a ∈ R₁
          rw [JouanolouTrick.affineTorsorCoord_eq_mul_div Q.s z hs _ b a]
          refine R₁.mul_mem (CubeExtension.le_of_mem_spec hR₁b
            (JouanolouTrick.affineTorsorCoord_mem_adjoinCoords Ab Q.s z hs b (hratio b Ab hAbeq) _)) ?_
          exact hd.1 (hRAb.2 a)
      · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hfiR₁
    have hmid := hB.mid hR₁b hPb hawayR₁
    rw [(hB.away_chart (hchart a A hAc) hfPa hf0).2] at hmid
    exact hmid.1

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
