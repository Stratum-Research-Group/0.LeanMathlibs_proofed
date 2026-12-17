import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealOfLocalRootsOfMaxNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isHomogeneous_of_mem_pow {j : ℕ} (G : TorusGrading k K j) (T : Set K) (hT : ∀ f ∈ T, IsHomogeneous G f) :
    ∀ e : ℕ, ∀ g ∈ T ^ e, IsHomogeneous G g := by
  intro e
  induction e with
  | zero => intro g hg; rw [pow_zero, Set.mem_one] at hg; subst hg; exact GradingProperties.isHomogeneous_one G
  | succ e ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hg
    exact GradingProperties.isHomogeneous_mul (ih a ha) (hT b hb)

theorem iSup_eq_of_le_of_exists_eq (T : Finset K) (φ : K → ℝ) (hφ : ∀ x, 0 ≤ φ x) (c : ℝ) (hle : ∀ f ∈ T, φ f ≤ c)
    (hat : ∃ f ∈ T, φ f = c) : (⨆ f ∈ T, φ f) = c := by
  obtain ⟨f0, hf0, hc⟩ := hat
  have hin : ∀ f : K, (⨆ (_ : f ∈ T), φ f) ≤ c := by
    intro f
    by_cases hf : f ∈ T
    · rw [ciSup_pos hf]; exact hle f hf
    · have : IsEmpty (f ∈ T) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty, ← hc]; exact hφ f0
  apply le_antisymm (ciSup_le hin)
  have bdd : BddAbove (Set.range fun f => ⨆ (_ : f ∈ T), φ f) := ⟨c, by rintro _ ⟨f, rfl⟩; exact hin f⟩
  exact le_ciSup_of_le bdd f0 (by rw [ciSup_pos hf0, hc])

theorem exists_homogeneous_generators_isCosupportedIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hId : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (G : LocalSeminorm k K → ℝ) (J : IdealSheaf k K)
    {d : ℕ} (hd : 0 < d) (hJ : IsCoherentIdeal F.X J) (hc : IsCosupportedIn F.X J (pullback F.X F.π)) (hXX : IsOpenSubspace F.X F.X)
    (hGpos : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X, 0 < G w) (hGJ : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X, G w ^ d = idealNorm F.X J w)
    {Ach : Subalgebra k K} (hA : IsNormalAffineChart Ach) (hAi : F.G.IsHomogeneous Ach) (hAX : spec Ach ⊆ F.X) {d' : ℕ} {T : Finset K}
    (hd' : 0 < d') (hT : ∀ f ∈ T, f ∈ Ach ∧ IsHomogeneous F.G f) (hv : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach), G w ^ d' = ⨆ f ∈ T, w.v f) :
    ∃ (d'' : ℕ) (T'' : Finset K), 0 < d'' ∧ (∀ f ∈ T'', f ∈ Ach ∧ IsHomogeneous F.G f) ∧
      IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T'' : Set K)) (pullback F.X F.π) ∧
      ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach), G w ^ d'' = ⨆ f ∈ T'', w.v f := by
  classical
  obtain ⟨S, hSf, ⟨hSA, hSgen⟩, hSh, -, -⟩ := hId.inv_fin F.idl F.πinv hA hAi hAX
  have hcπ : IsCosupportedIn F.X J F.π := fun R hR => by
    have := hc R hR; rwa [hId.pull_self F.var F.idl hR] at this
  obtain ⟨M, hM⟩ := hId.pow_le F.var hJ F.idl hcπ
  refine ⟨d * d', T.image (· ^ d) ∪ hSf.toFinset.image (· ^ (M * d')), Nat.mul_pos hd hd', ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.1 hf with h | h
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
      exact ⟨Ach.pow_mem (hT g hg).1 _, GradingProperties.isHomogeneous_pow (hT g hg).2 _⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
      have hs' := hSf.mem_toFinset.1 hs
      exact ⟨Ach.pow_mem (hSA hs') _, GradingProperties.isHomogeneous_pow (hSh s hs') _⟩
  · intro R' hR' x hx
    rw [hId.pull_self F.var F.idl (hAX hR'), hSgen R' hR'] at hx
    have hAR : Ach ≤ R' := ((hB.spec_iff (A := Ach) (R := R')).1 hR').2.1
    refine CubeExtension.spanIn_subset_radicalIn ?_ hx
    intro s hs
    refine ⟨hAR (hSA hs), M * d', ?_⟩
    show s ^ (M * d') ∈ spanIn R' (spanIn R' _)
    rw [spanIn_spanIn]
    exact Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨s, hSf.mem_toFinset.2 hs, rfl⟩)))
  · intro w hw
    obtain ⟨hwX, hwπ, R0, ⟨hR0A, hR0z⟩, hc0⟩ := hw
    have hR0X := hAX hR0A
    have hwX' : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X := ⟨hwX, hwπ, R0, ⟨hR0X, hR0z⟩, hc0⟩
    have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach) := ⟨hwX, hwπ, R0, ⟨hR0A, hR0z⟩, hc0⟩
    have hAR : Ach ≤ R0 := ((hB.spec_iff (A := Ach) (R := R0)).1 hR0A).2.1
    have hpos : 0 < ⨆ f ∈ T, w.v f := by rw [← hv w hwA]; exact pow_pos (hGpos w hwX') _
    obtain ⟨g, hg, h1, hmax⟩ := exists_iSup_eq_of_pos T w.v w.nonneg hpos
    have hGg : G w ^ d' = w.v g := by rw [hv w hwA, h1]
    obtain ⟨hJR, -, TJ, hTJf, ⟨t, htT, -⟩, hJT⟩ := hId.at_pt hXX hJ hR0X
    have hTJR : TJ ⊆ R0 := fun x hx => hJR (by rw [hJT]; exact Submodule.subset_span hx)
    obtain ⟨-, hle⟩ := hP.norm F.var hR0X hc0 hTJf ⟨t, htT⟩ hTJR hJT
    symm
    apply iSup_eq_of_le_of_exists_eq _ _ w.nonneg
    · intro f hf
      rcases Finset.mem_union.1 hf with h | h
      · obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 h
        show w.v (f' ^ d) ≤ _
        rw [toFun_pow w (hc0.1 (hAR (hT f' hf').1)), mul_comm d d', pow_mul, hGg]
        exact pow_le_pow_left₀ (w.nonneg _) (hmax f' hf') d
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
        have hs' := hSf.mem_toFinset.1 hs
        have hsR : s ∈ w.R := hc0.1 (hAR (hSA hs'))
        have hsπ : s ∈ F.π R0 := by rw [hSgen R0 hR0A]; exact Submodule.subset_span hs'
        have hsM : s ^ M ∈ J R0 :=
          hM M le_rfl R0 hR0X (Submodule.pow_mem_pow _ (Submodule.subset_span hsπ) M)
        show w.v (s ^ (M * d')) ≤ _
        rw [pow_mul, toFun_pow w (w.R.pow_mem hsR M), pow_mul]
        exact pow_le_pow_left₀ (w.nonneg _) (by rw [hGJ w hwX']; exact hle _ hsM) d'
    · exact ⟨g ^ d, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg),
        by rw [toFun_pow w (hc0.1 (hAR (hT g hg).1)), mul_comm d d', pow_mul, hGg]⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousGenerators
