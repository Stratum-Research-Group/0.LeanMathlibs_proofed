import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TubeMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem ballsPreservePoints_of_ballTranslationProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hF : BallTranslationProperties k) (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k)
    (hV : ValuativeCriterion k) (hP : ValuativePointProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) : BallsPreservePoints k := by
  intro A B i T N s V Cf c J' hBS H z hz y hy hzy p hp
  have hzPt : IsPoint z := isPoint_of_mem_variety Cf.var hz
  have hzLoc : IsLocalSubalgebra z := (hB.pt hzPt).1
  obtain ⟨R₀, hR₀, j, hj, hj0, _, rfl, hzspec, hzR₀⟩ := hBS.loc.op.1 hz
  have hR₀' := hR₀
  rw [hBS.cube.X_eq] at hR₀'
  obtain ⟨x, hx, hR₀x, hR₀spec⟩ := hR₀'
  obtain ⟨x', hx', _, _, _, _, _, _, hyx'⟩ := hBS.op.1 hy
  have hyPt : IsPoint y := isPoint_of_mem_variety (hN.var A.F.var hBS.st.1.1).1 (hBS.op.1 hy)
  have hyLoc : IsLocalSubalgebra y := (hB.pt hyPt).1
  have hxx' : x' = x :=
    hVar.dom_eq A.F.var hx' hx (isLocalSubalgebra_comap i hzLoc) (dominates_trans (dominates_comap i hzy) hyx')
      (dominates_comap i (dominates_trans hzR₀ hR₀x))
  rw [hxx'] at hyx'
  obtain ⟨g₀, hg₀x, hg₀0, hπx⟩ := exists_boundaryIdeal_eq_spanIn_singleton hI A.pp hx
  have hxy : x ≤ y := hyx'.1
  have hπy : A.boundaryIdeal y = spanIn y {g₀} := by
    show pullback A.F.X A.F.π y = _
    rw [hI.pull_at A.F.var hx hyLoc hyx', hπx, TorusPresentationProperties.spanIn_spanIn hxy]
  have hg₀y : g₀ ∈ y := hxy hg₀x
  have hspan_sub : spanIn y {g₀} ⊆ y := by
    intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [Subalgebra.smul_def]; exact y.mul_mem a.2 hg₀y
  have hπy_sub : A.boundaryIdeal y ⊆ y := by rw [hπy]; exact hspan_sub
  have hπy0 : ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := ⟨g₀, by rw [hπy]; exact Submodule.subset_span rfl, hg₀0⟩
  have hg₀mono : g₀ ∈ monomials A.boundaryIdeal y :=
    ⟨hg₀y, hg₀0, fun f hf => ⟨hπy_sub hf, 1, by rw [pow_one]; rwa [hπy] at hf⟩⟩
  have hR₀z : R₀ ≤ z := hzR₀.1
  have hTz : T ∈ z := hR₀z (mem_of_mem_spec_normalization hR₀spec (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩))))
  have hT0 : T ≠ 0 := hBS.cube.indep.ne_zero ()
  have hyz : y.map i ≤ z := hzy.1
  obtain ⟨hcoefy, hscale⟩ := hasCoeffsIn_expansion_of_isBallPresentation hF i A.boundaryIdeal y z T p hyPt hπy_sub hπy0 hp hyz hTz
  have hτT : p.τ T = C T := by have := p.apply_radius; rwa [hp.1] at this
  have hTinv : p.τ T⁻¹ = C T⁻¹ := by
    have h1 : p.τ T⁻¹ * C T = 1 := by rw [← hτT, ← map_mul, inv_mul_cancel₀ hT0, map_one]
    calc p.τ T⁻¹ = p.τ T⁻¹ * (C T * C T⁻¹) := by rw [← map_mul, mul_inv_cancel₀ hT0, map_one, mul_one]
      _ = (p.τ T⁻¹ * C T) * C T⁻¹ := by ring
      _ = C T⁻¹ := by rw [h1, one_mul]
  have h2 : Submodule.span x (A.F.π x) = Submodule.span x {g₀} := by rw [hπx]; exact Submodule.span_eq _
  have hpowN : g₀ ^ N ∈ powIdeal A.F.π N x := by
    show g₀ ^ N ∈ ((Submodule.span x (A.F.π x)) ^ N : Submodule x A.K)
    rw [h2, Submodule.span_pow, Set.singleton_pow]; exact Submodule.subset_span rfl
  have hgen : ∀ f ∈ ((x.map i : Set B.K) ∪ Set.range (fun _ : Unit => T) ∪
      ⋃ a : Unit, (fun f => i f / T) '' powIdeal A.F.π N x), HasCoeffsIn (z : Set B.K) (p.τ f) := by
    rintro f ((hf | ⟨_, rfl⟩) | hf)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hf
      exact hcoefy a (hxy ha)
    · rw [hτT]; exact hasCoeffsIn_C hTz
    · simp only [Set.mem_iUnion] at hf
      obtain ⟨-, a, ha, rfl⟩ := hf
      obtain ⟨b, hb⟩ : ∃ b : x, b • g₀ ^ N = a := by
        have : a ∈ Submodule.span x {g₀ ^ N} := by
          rw [← Set.singleton_pow, ← Submodule.span_pow, ← h2]; exact ha
        exact Submodule.mem_span_singleton.mp this
      rw [Subalgebra.smul_def, smul_eq_mul] at hb
      have hmemgen : i (g₀ ^ N) / T ∈ z := hR₀z (mem_of_mem_spec_normalization hR₀spec
        (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr ⟨(), g₀ ^ N, hpowN, rfl⟩))))
      obtain ⟨U, hU, -, hτg⟩ := hscale g₀ hg₀mono
      have hia : i a / T = i b * i g₀ ^ N * T⁻¹ := by rw [← hb, map_mul, map_pow, div_eq_mul_inv]
      have heq : p.τ (i a / T) = C (i (g₀ ^ N) / T) * (p.τ (i b) * U ^ N) := by
        rw [hia, map_mul, map_mul, map_pow, hτg, hTinv, map_pow, div_eq_mul_inv, map_mul, map_pow]
        ring
      rw [heq]
      exact hasCoeffsIn_mul (hasCoeffsIn_C hmemgen) (hasCoeffsIn_mul (hcoefy b (hxy b.2)) (hasCoeffsIn_pow hU N))
  have hA₀frac : IsFractionSubalgebra (Algebra.adjoin k ((x.map i : Set B.K) ∪ Set.range (fun _ : Unit => T) ∪
      ⋃ a : Unit, (fun f => i f / T) '' powIdeal A.F.π N x)) :=
    isFractionSubalgebra_of_adjoin_eq_top i (fun _ : Unit => T) hBS.cube.gen x (hB.pt (isPoint_of_mem_variety A.F.var hx)).2.2.1 _
      (fun f hf => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.mpr ⟨f, hf, rfl⟩))))
      (fun _ => Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  have hR₀keep : ∀ f ∈ R₀, HasCoeffsIn (z : Set B.K) (p.τ f) :=
    hF.into p.τ _ R₀ z p.id0 hzPt hA₀frac (hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) p.τ hgen) hR₀spec hR₀z
  obtain ⟨hJsub, -, T₀, hT₀fin, ⟨t₀, ht₀, -⟩, hT₀⟩ := hI.at_pt (isOpenIn_self B.F.var) hBS.loc.st.1.1 hR₀
  have hT₀sub : T₀ ⊆ R₀ := fun t ht => hJsub (by rw [hT₀]; exact Submodule.subset_span ht)
  have hdivz : ∀ f ∈ J' R₀, f / j ∈ z := fun f hf =>
    mem_of_mem_spec_normalization hzspec (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hval : ∀ w : SeminormPoint k B.K, w.R = ⊤ → w.HasCenterOn z → ∀ f ∈ J' R₀, ∀ d, w.v (coeff d (p.τ f)) ≤ w.v j := by
    intro w hw hcz f hf d
    have hwt : w ∈ B.F.tube {z} := mem_tube_of_hasCenter hI hVar A B i _ _ hBS.cube w hw hcz
    have hg := H z hz y hy hzy p hp w hwt R₀ hR₀ hzR₀ f hf
    have h1 : w.v (coeff d (p.τ f)) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (p.τ f) :=
      le_ciSup (f := fun d => w.v (coeff d (p.τ f)))
        ⟨1, by rintro _ ⟨d', rfl⟩; exact (hcz.2 _ (hR₀keep f (hJsub hf) d')).1⟩ d
    obtain ⟨⟨g, hgT, hgn⟩, -⟩ := hP.norm B.F.var hR₀ (hasCenter_of_dominates hcz hzR₀) hT₀fin ⟨t₀, ht₀⟩ hT₀sub hT₀
    have hgJ : g ∈ J' R₀ := by rw [hT₀]; exact Submodule.subset_span hgT
    have h3 : w.v g ≤ w.v j := by
      have hm := w.mul (g / j) (by rw [hw]; trivial) j (by rw [hw]; trivial)
      rw [div_mul_cancel₀ g hj0] at hm
      rw [hm]
      calc w.v (g / j) * w.v j ≤ 1 * w.v j :=
            mul_le_mul_of_nonneg_right (hcz.2 _ (hdivz g hgJ)).1 (w.nonneg j)
        _ = w.v j := one_mul _
    have : B.idealNorm J' w = w.v g := hgn
    linarith
  have hdc : ∀ f ∈ J' R₀, ∀ d, coeff d (p.τ f) / j ∈ z := fun f hf d =>
    div_mem_of_forall_toFun_le hV hzPt (fun w hw hcz => hval w hw hcz f hf d)
  have hgen2 : ∀ f ∈ (R₀ : Set B.K) ∪ (fun f => f / j) '' J' R₀, HasCoeffsIn (z : Set B.K) (p.τ f) := by
    rintro f (hf | ⟨f, hf, rfl⟩)
    · exact hR₀keep f hf
    · exact hasCoeffsIn_expansion_div hS p.τ z hj0 (hdc j hj) (hdc f hf) (p.id0 j)
  have hA₁frac : IsFractionSubalgebra (Algebra.adjoin k ((R₀ : Set B.K) ∪ (fun f => f / j) '' J' R₀)) :=
    isFractionSubalgebra_mono (hB.pt (isPoint_of_mem_variety B.F.var hR₀)).2.2.1 (fun f hf => Algebra.subset_adjoin (Or.inl hf))
  exact hF.into p.τ _ z z p.id0 hzPt hA₁frac (hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) p.τ hgen2) hzspec le_rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube
