import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.NaturalPolydiscAlgebra
section

universe u

section

section
variable {l : ℕ} {S : Type u} [CommRing S] (𝒜 : (Fin l → ℤ) → AddSubgroup S) [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.exists_inv_mem_degreeZero_of_isUnit {w : S} (hw : w ∈ 𝒜 0) (hu : IsUnit w) : ∃ w' ∈ 𝒜 0, w * w' = 1 := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨(DirectSum.decompose 𝒜 (↑u⁻¹ : S) 0 : S), (DirectSum.decompose 𝒜 (↑u⁻¹ : S) 0).2, ?_⟩
  rw [← DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 hw, Units.mul_inv,
    DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.mul_mem_degreeZero {a b : S} (ha : a ∈ 𝒜 0) (hb : b ∈ 𝒜 0) : a * b ∈ 𝒜 0 := by
  simpa using SetLike.mul_mem_graded ha hb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.toDegreeZero {SB : Type u} [CommRing SB] (Φ : SB →+* S) (h : ∀ s, Φ s ∈ 𝒜 0) : SB →+* 𝒜 0 where
  toFun s := ⟨Φ s, h s⟩
  map_one' := Subtype.ext (map_one Φ)
  map_mul' a b := Subtype.ext (map_mul Φ a b)
  map_zero' := Subtype.ext (map_zero Φ)
  map_add' a b := Subtype.ext (map_add Φ a b)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.map_mem_span_of_mem_map_span {R E T : Type u} [CommRing R] [CommRing E] [CommRing T] (κ : R →+* E) (j : E →+* T)
    {ι : Type} (s : ι → R) {w : E} (hw : w ∈ (Ideal.span (Set.range s)).map κ) :
    j w ∈ Ideal.span (Set.range fun i => j (κ (s i))) := by
  have := Ideal.mem_map_of_mem j hw
  rwa [Ideal.map_map, Ideal.map_span, ← Set.range_comp] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.mem_map_of_retraction_eq_zero {Λ E : Type u} [CommRing Λ] [CommRing E] (I : Ideal Λ) (κ : Λ →+* E) (rE : E →+* Λ ⧸ I)
    (hr : rE.comp κ = Ideal.Quotient.mk I) (hc : ∀ z : E, ∃ y : Λ, z - κ y ∈ I.map κ) {z : E}
    (hz : rE z = 0) : z ∈ I.map κ := by
  have hle : I.map κ ≤ RingHom.ker rE := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hr, Ideal.mk_ker]
  obtain ⟨y, hy⟩ := hc z
  have h1 : rE (z - κ y) = 0 := hle hy
  have h2 : Ideal.Quotient.mk I y = 0 := by
    rw [map_sub, hz, zero_sub, neg_eq_zero] at h1
    rw [← hr]; exact h1
  have h3 : κ y ∈ I.map κ := Ideal.mem_map_of_mem κ (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  simpa using Ideal.add_mem _ hy h3

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB]

open MvPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.exists_naturalPolydiscAlgebra_gradedModPowers (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ExistsEtaleNeighborhood.{u, 0}) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedEtaleBaseChange.{u}) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ExistsDegreeZeroUnitFactor.{u}) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.MapEquationSubMemSpanMonomial.{u})
    {Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l Ch) (N : ℕ)
    (𝒜 : (Fin l → ℤ) → AddSubgroup S) [GradedRing 𝒜] (hΦ0 : ∀ sB, B.L.Φ sB ∈ 𝒜 0) (hFF0 : Ch.equation p ∈ 𝒜 0) :
    ∃ (S₁ : Type u) (_ : CommRing S₁) (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (𝒜₁ : (Fin l → ℤ) → AddSubgroup S₁)
      (_ : GradedRing 𝒜₁), (∀ l' s, s ∈ 𝒜 l' → G.ι₁ s ∈ 𝒜₁ l') ∧ (∀ i, G.bv i ∈ 𝒜₁ 0) ∧
        (∀ sB, G.ψ sB ∈ 𝒜₁ 0) ∧ G.FFn ∈ 𝒜₁ 0 := by
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : SB →+* 𝒜 0, ∀ s, ((Φ' s : 𝒜 0) : S) = B.L.Φ s :=
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.toDegreeZero 𝒜 B.L.Φ hΦ0, fun _ => rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : 𝒜 0, (T0 : S) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N := ⟨Φ' _, hΦ' _⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : MvPolynomial (Fin nB) ℤ →+* MvPolynomial (Fin nB) (𝒜 0),
      ∀ i, θ (X i) = C (Φ' (CB.coord i)) + C (Φ' (CB.logCoordOrOne i)) * C T0 * X i :=
    ⟨eval₂Hom (Int.castRingHom _) (fun i => C (Φ' (CB.coord i)) + C (Φ' (CB.logCoordOrOne i)) * C T0 * X i),
      fun i => by simp⟩
  obtain ⟨φ, hφd⟩ : ∃ φ : SB →+* MvPolynomial (Fin nB) (𝒜 0) ⧸
      Ideal.span (Set.range fun i => C T0 * (X i : MvPolynomial (Fin nB) (𝒜 0))),
      ∀ s, φ s = Ideal.Quotient.mk _ (C (Φ' s)) := ⟨(Ideal.Quotient.mk _).comp (C.comp Φ'), fun _ => rfl⟩
  have hφ : φ.comp CB.τ = (Ideal.Quotient.mk _).comp θ := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (fun i => ?_)
    change φ (CB.coord i) = Ideal.Quotient.mk _ (θ (X i))
    rw [hφd, hθ, Ideal.Quotient.eq]
    have e : C (Φ' (CB.coord i)) - (C (Φ' (CB.coord i)) + C (Φ' (CB.logCoordOrOne i)) * C T0 * X i) =
        -(C (Φ' (CB.logCoordOrOne i)) * (C T0 * (X i : MvPolynomial (Fin nB) (𝒜 0)))) := by ring
    rw [e]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨E, _, κ, ψE, rE, hκe, hκf, hψE, hrκ, hrψE, hcE⟩ :=
    hA (MvPolynomial (Fin nB) ℤ) (MvPolynomial (Fin nB) (𝒜 0)) SB CB.τ CB.etale CB.eft θ _ φ hφ
  obtain ⟨S₁, _, 𝒜₁, _, ι₁, j, hι, hj0, hjC, het, hef, huniv, hgen⟩ := hB l nB S E 𝒜 κ hκe hκf
  have hLI : ∀ w ∈ (Ideal.span (Set.range fun i => C T0 * (X i : MvPolynomial (Fin nB) (𝒜 0)))).map κ,
      j w ∈ Ideal.span (Set.range fun i => ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i))) := by
    intro w hw
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.map_mem_span_of_mem_map_span κ j _ hw
    have e : (fun i => j (κ (C T0 * (X i : MvPolynomial (Fin nB) (𝒜 0))))) =
        fun i => ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i)) := funext fun i => by rw [map_mul, map_mul, hjC, hT0]
    rwa [e] at h
  have hjκ : ∀ y, j (κ y) = eval₂Hom ι₁ (fun i => j (κ (X i))) (MvPolynomial.map (algebraMap (𝒜 0) S) y) := by
    intro y
    have e : j.comp κ = (eval₂Hom ι₁ (fun i => j (κ (X i)))).comp (MvPolynomial.map (algebraMap (𝒜 0) S)) :=
      MvPolynomial.ringHom_ext (fun a => by simp [hjC]) (fun i => by simp)
    exact RingHom.congr_fun e y
  have hc3 : ∀ z : S₁, ∃ y : MvPolynomial (Fin nB) S, z - eval₂Hom ι₁ (fun i => j (κ (X i))) y ∈
      Ideal.span (Set.range fun i => ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i))) := by
    intro z
    refine AddSubmonoid.closure_induction
      (motive := fun z _ => ∃ y : MvPolynomial (Fin nB) S, z - eval₂Hom ι₁ (fun i => j (κ (X i))) y ∈
        Ideal.span (Set.range fun i => ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i)))) ?_ ?_ ?_ (hgen z)
    · rintro x ⟨s, e, rfl⟩
      obtain ⟨y, hy⟩ := hcE e
      refine ⟨C s * MvPolynomial.map (algebraMap (𝒜 0) S) y, ?_⟩
      have h := hLI _ hy
      rw [map_sub, hjκ] at h
      rw [map_mul, eval₂Hom_C, ← mul_sub]
      exact Ideal.mul_mem_left _ _ h
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      have e : x + y - eval₂Hom ι₁ (fun i => j (κ (X i))) (a + b) =
          (x - eval₂Hom ι₁ (fun i => j (κ (X i))) a) + (y - eval₂Hom ι₁ (fun i => j (κ (X i))) b) := by
        rw [map_add]; ring
      rw [e]; exact Ideal.add_mem _ ha hb
  have hle : Ideal.span (Set.range fun i => C T0 * (X i : MvPolynomial (Fin nB) (𝒜 0))) ≤
      (Ideal.span (Set.range fun i => C (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * (X i : MvPolynomial (Fin nB) S))).comap
        (MvPolynomial.map (algebraMap (𝒜 0) S)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, SetLike.GradeZero.algebraMap_apply, hT0]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨h, hhι, hhj⟩ := huniv _ ((Ideal.Quotient.mk _).comp C)
    ((Ideal.quotientMap _ (MvPolynomial.map (algebraMap (𝒜 0) S)) hle).comp rE) (fun a => by
      have e := RingHom.congr_fun hrκ (C a)
      simp only [RingHom.comp_apply] at e ⊢
      rw [e, Ideal.quotientMap_mk, MvPolynomial.map_C, SetLike.GradeZero.algebraMap_apply])
  have hh1 : ∀ s, h (ι₁ s) = Ideal.Quotient.mk _ (C s) := fun s => RingHom.congr_fun hhι s
  have hh2 : ∀ e, h (j e) = Ideal.quotientMap _ (MvPolynomial.map (algebraMap (𝒜 0) S)) hle (rE e) :=
    fun e => RingHom.congr_fun hhj e
  have hr : h.comp (eval₂Hom ι₁ (fun i => j (κ (X i)))) = Ideal.Quotient.mk _ := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, eval₂Hom_C, hh1]
    · rw [RingHom.comp_apply, eval₂Hom_X', hh2, ← RingHom.comp_apply rE κ, hrκ, Ideal.quotientMap_mk,
        MvPolynomial.map_X]
  have hrψ : ∀ sB, h (j (ψE sB)) = Ideal.Quotient.mk _ (C (B.L.Φ sB)) := by
    intro sB
    rw [hh2, ← RingHom.comp_apply rE ψE, hrψE, hφd, Ideal.quotientMap_mk, MvPolynomial.map_C,
      SetLike.GradeZero.algebraMap_apply, hΦ']
  have hψ : ∀ i, j (ψE (CB.coord i)) =
      ι₁ (B.L.Φ (CB.coord i)) + ι₁ (B.L.Φ (CB.logCoordOrOne i)) * ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i)) := by
    intro i
    have e : ψE (CB.coord i) = κ (θ (X i)) := RingHom.congr_fun hψE (X i)
    rw [e, hθ, map_add, map_mul, map_mul, map_add, map_mul, map_mul, hjC, hjC, hjC, hΦ', hΦ', hT0]
  have hψΦ : ∀ sB, j (ψE sB) - ι₁ (B.L.Φ sB) ∈
      Ideal.span (Set.range fun i => ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i))) := by
    intro sB
    have hz : rE (ψE sB - κ (C (Φ' sB))) = 0 := by
      rw [map_sub, ← RingHom.comp_apply rE ψE, hrψE, hφd, ← RingHom.comp_apply rE κ, hrκ, sub_self]
    have h' := hLI _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.mem_map_of_retraction_eq_zero _ κ rE hrκ hcE hz)
    rwa [map_sub, hjC, hΦ'] at h'
  obtain ⟨w, hw0, hwu, hw⟩ := hU l S 𝒜 (B.L.Φ (CB.equation p)) (Ch.equation p) B.L.v (hΦ0 _) hFF0 B.L.v_unit B.L.map_relation
  obtain ⟨w', hw'0, hww'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.exists_inv_mem_degreeZero_of_isUnit 𝒜 hw0 hwu
  have hΔ := hF p nB SB S₁ CB (j.comp ψE) (ι₁.comp B.L.Φ) (ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N)) (fun i => j (κ (X i))) hψ hψΦ
  have hΔ' : j (ψE (CB.equation p)) - ι₁ (B.L.Φ (CB.equation p)) ∈
      Ideal.span (Set.range fun i => ι₁ (∏ k, Ch.coord k ^ Ch.α k) * ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i))) := by
    refine (Ideal.span_le.mpr ?_) hΔ
    rintro _ ⟨i, rfl⟩
    have e : (ι₁.comp B.L.Φ) (∏ k, CB.coord k ^ CB.α k) * ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i)) =
        ι₁ B.L.wπ * (ι₁ (∏ k, Ch.coord k ^ Ch.α k) * ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i))) := by
      rw [RingHom.comp_apply, B.L.hπ, map_mul]; ring
    simp only [SetLike.mem_coe]
    rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hFF : j (ψE (CB.equation p)) =
      ι₁ w * (ι₁ (Ch.equation p) + ι₁ w' * (j (ψE (CB.equation p)) - ι₁ (B.L.Φ (CB.equation p)))) := by
    have e1 : ι₁ w * ι₁ (Ch.equation p) = ι₁ (B.L.Φ (CB.equation p)) := by rw [← map_mul, ← hw]
    have e2 : ι₁ w * ι₁ w' = 1 := by rw [← map_mul, hww', map_one]
    linear_combination (-1 : S₁) * e1 - (j (ψE (CB.equation p)) - ι₁ (B.L.Φ (CB.equation p))) * e2
  have hFFmod : ι₁ (Ch.equation p) + ι₁ w' * (j (ψE (CB.equation p)) - ι₁ (B.L.Φ (CB.equation p))) - ι₁ (Ch.equation p) ∈
      Ideal.span (Set.range fun i => ι₁ (∏ k, Ch.coord k ^ Ch.α k) * ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * j (κ (X i))) := by
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ hΔ'
  have hFF0' : ι₁ (Ch.equation p) + ι₁ w' * (j (ψE (CB.equation p)) - ι₁ (B.L.Φ (CB.equation p))) ∈ 𝒜₁ 0 :=
    add_mem (hι 0 _ hFF0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.mul_mem_degreeZero 𝒜₁ (hι 0 _ hw'0) (sub_mem (hj0 _) (hι 0 _ (hΦ0 _))))
  exact ⟨S₁, inferInstance,
    { ι₁ := ι₁, bv := fun i => j (κ (X i)), etale := het, eft := hef, c3 := hc3, r := h, hr := hr,
      ψ := j.comp ψE, hrψ := hrψ, hψ := hψ, hψΦ := hψΦ,
      FFn := ι₁ (Ch.equation p) + ι₁ w' * (j (ψE (CB.equation p)) - ι₁ (B.L.Φ (CB.equation p))),
      baseEquation_eq_unit_mul := ⟨ι₁ w, hwu.map ι₁, hFF⟩, hFFmod := hFFmod }, 𝒜₁, inferInstance, hι,
    fun i => hj0 _, fun sB => hj0 _, hFF0'⟩

end

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.NaturalPolydiscAlgebra.NaturalPolydiscAlgebra
