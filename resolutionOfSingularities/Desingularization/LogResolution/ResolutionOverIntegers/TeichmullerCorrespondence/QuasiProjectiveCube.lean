import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame
universe u

namespace PassesToCube
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

def withTrivialGrading (hV : VarietyProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) : EquivariantBoundaryVariety k K 0 where
  X := F.X
  G := trivialGrading k K
  π := F.π
  var := F.var
  inv := fun R hR => by
    obtain ⟨A, hA, hRA, hAX⟩ := hV.pt F.var hR
    exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAX⟩
  idl := F.idl
  πinv := fun A hA _ hAX => by
    obtain ⟨S, -, hSA, -, hgen⟩ := F.idl A hA hAX
    exact ⟨S, hSA, fun f _ => ⟨0, Submodule.mem_top⟩, hgen⟩
  reg := F.reg
  p := F.p
  p_prime := F.p_prime
  p_nonunit := F.p_nonunit
  pπ := F.pπ
  πdeg0 := fun R hR => by
    obtain ⟨A, hA, hRA, hAX⟩ := hV.pt F.var hR
    obtain ⟨S, -, hSA, -, hgen⟩ := F.idl A hA hAX
    exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAX, S, hSA, fun f _ => Submodule.mem_top, hgen⟩

theorem isHomogeneous_prod {j : ℕ} (G : TorusGrading k K j) {n : ℕ} (s : Fin n → K) (hs : ∀ i, IsHomogeneous G (s i)) :
    IsHomogeneous G (∏ i, s i) := by
  refine Finset.prod_induction _ (IsHomogeneous G) ?_ ⟨0, G.one⟩ (fun i _ => hs i)
  rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
  exact ⟨l + l', G.mul l l' a b hl hl'⟩

variable [FaithfulSMul k K']

theorem isHomogeneous_adjoinElement (hG : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {μ : K'}
    (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) (hmu : μ ∈ G'.pc (Fin.snoc 0 1))
    {A : Subalgebra k K} (hA : G.IsHomogeneous A) (hAfg : A.FG) : G'.IsHomogeneous (adjoinElement A μ) := by
  obtain ⟨T, -, hT, rfl⟩ := hG.gens hA hAfg
  have heq : adjoinElement (Algebra.adjoin k T) μ =
      Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ (algebraMap K K' '' T ∪ {μ})) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ (⟨a, ha, rfl⟩ | hx)
      · have h1 : (IsScalarTower.toAlgHom k K K') a ∈
            (Algebra.adjoin k T).map (IsScalarTower.toAlgHom k K K') := ⟨a, ha, rfl⟩
        rw [AlgHom.map_adjoin] at h1
        exact Algebra.adjoin_mono (fun y hy => Or.inr (Or.inl hy)) h1
      · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
    · apply Algebra.adjoin_le
      rintro _ (hx | ⟨t, ht, rfl⟩ | hx)
      · obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx; exact Subalgebra.algebraMap_mem _ r
      · exact mapToExtensionField_le_adjoinElement _ μ (algebraMap_mem_mapToExtensionField (Algebra.subset_adjoin ht))
      · rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoinElement_self _ μ
  rw [heq]
  refine hG.adjoin (isHomogeneous_bot G') ?_
  rintro _ (⟨t, ht, rfl⟩ | hx)
  · obtain ⟨l, hl⟩ := hT t ht
    exact ⟨_, hup _ _ hl⟩
  · rw [Set.mem_singleton_iff.1 hx]; exact ⟨_, hmu⟩

end PassesToCube

theorem passesToCube_of_chartAxioms (k : Type u) [CommRing k] (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) :
    PassesToCube k := by
  intro K _ _ _ j F c₀ K' _ _ _ _ μ F' hQP hc htr hadj hX hup hmu
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨Q⟩ := hQP
  have hμ0 : μ ≠ 0 := ne_zero_of_transcendental (K := K) htr
  have hover := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj
  obtain ⟨G0, hG0⟩ := toricExtensionGradingExists k K 0 (trivialGrading k K) K' μ htr hadj
  refine ⟨{ M := Q.M, s := fun i => algebraMap K K' (Q.s i), ne := ?_, hom := ?_, aff := ?_, cover := ?_ }⟩
  · intro i h; exact Q.ne i ((map_eq_zero_iff _ (algebraMap K K').injective).1 h)
  · intro i; obtain ⟨l, hl⟩ := Q.hom i; exact ⟨_, hup l _ hl⟩
  · intro i
    obtain ⟨A, hA, hAi, hAsp⟩ := Q.aff i
    have hAX : spec A ⊆ F.X := fun R hR => by rw [hAsp] at hR; exact hR.1
    obtain ⟨S, hSA, hSh, hSg⟩ := F.πinv A hA hAi hAX
    obtain ⟨T, hTS, hTf, hTe⟩ := hB.fin_span (hB.chart hA).1 hSA
    have hTA : T ⊆ A := hTS.trans hSA
    have hπT : ∀ R ∈ spec A, F.π R = spanIn R T := fun R hR => by
      rw [hSg R hR, ← CubeVariety.spanIn_spanIn_of_le (le_of_mem_spec hR) S, ← hTe, CubeVariety.spanIn_spanIn_of_le (le_of_mem_spec hR)]
    have hp : IsInvariantGeneratingChart (PassesToCube.withTrivialGrading hV F) A T := ⟨hA, trivialGrading_isHomogeneous A, hAX, hTA, fun _ _ => Submodule.mem_top, hπT⟩
    obtain ⟨hch, -, hsp, -⟩ := isNormalAffineChart_toricExtensionChart hB hG hV hI hN (PassesToCube.withTrivialGrading hV F) c₀ htr hadj hG0 hp
    refine ⟨toricExtensionChart A T c₀ μ, hch, ?_, ?_⟩
    · rw [toricExtensionChart_eq_normalizedBlowupChart subset_rfl (fun x hx => Submodule.subset_span hx) c₀ hμ0]
      refine (hN.blc_chart (isNormalAffineChart_adjoinElement hA htr hadj) (generatorsMuAndPow_finite hTf c₀ μ)).2 F'.G
        (PassesToCube.isHomogeneous_adjoinElement hG hup hmu hAi hA.1) ?_ ⟨_, hmu⟩
      rintro _ (hx | ⟨t, ht, rfl⟩)
      · rw [Set.mem_singleton_iff.1 hx]; exact ⟨_, hmu⟩
      · obtain ⟨s, hs, rfl⟩ := mem_pow_iff_exists_prod.1 ht
        obtain ⟨l, hl⟩ := PassesToCube.isHomogeneous_prod F.G s (fun i => hSh _ (hTS (hs i)))
        exact ⟨_, hup l _ hl⟩
    · rw [hsp, hX]
      ext R'
      constructor
      · rintro ⟨hcube, hupA⟩
        refine ⟨hcube, fun l => ?_⟩
        have hmem : Q.s l / Q.s i ∈ A := hB.mem_local.2 (fun R hR => by rw [hAsp] at hR; exact hR.2 l)
        have := hupA (algebraMap_mem_mapToExtensionField hmem)
        rwa [map_div₀] at this
      · rintro ⟨hcube, hl⟩
        refine ⟨hcube, ?_⟩
        obtain ⟨-, R, hR, hd, -⟩ := hover R' hcube
        obtain ⟨m, hm⟩ := Q.cover R hR
        have hdl : ∀ l, Q.s l / Q.s i ∈ comapBase R' := fun l => by
          show algebraMap K K' _ ∈ R'; rw [map_div₀]; exact hl l
        have hu : Q.s i / Q.s m ∈ R := hm i
        have hinv : Q.s m / Q.s i ∈ R := by
          by_contra hc'
          have hnu : Q.s i / Q.s m ∈ nonUnitsIn R := ⟨hu, fun hU => hc' (by simpa [inv_div] using hU.2.2)⟩
          exact (hd.2 hnu).2 ⟨hd.1 hu, div_ne_zero (Q.ne i) (Q.ne m), by rw [inv_div]; exact hdl m⟩
        have hRA : R ∈ spec A := by
          rw [hAsp]; refine ⟨hR, fun l => ?_⟩
          have : Q.s l / Q.s i = Q.s l / Q.s m * (Q.s m / Q.s i) := by field_simp [Q.ne i, Q.ne m]
          rw [this]; exact R.mul_mem (hm l) hinv
        rintro _ ⟨a, ha, rfl⟩
        exact hd.1 (le_of_mem_spec hRA ha)
  · intro R' hR'
    rw [hX] at hR'
    obtain ⟨-, R, hR, hd, -⟩ := hover R' hR'
    obtain ⟨i, hi⟩ := Q.cover R hR
    refine ⟨i, fun l => ?_⟩
    show algebraMap K K' (Q.s l) / algebraMap K K' (Q.s i) ∈ R'
    rw [← map_div₀]; exact hd.1 (hi l)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
