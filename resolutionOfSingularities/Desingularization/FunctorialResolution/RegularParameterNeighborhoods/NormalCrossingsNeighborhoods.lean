import Desingularization.FunctorialResolution.OpennessOfRegularLocus.FiniteTypeAlgebras
import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.ExtendingParameters
import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.Generizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
namespace Desingularization.FunctorialResolution.RegularParameterNeighborhoods.NormalCrossingsNeighborhoods
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.fromSpec_mem_basicOpen_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) (g : Γ(X, U)) : hU.fromSpec q ∈ X.basicOpen g ↔ g ∉ q.asIdeal := by
  show q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  rfl

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_nbhd_normalCrossings (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType s] {ι : Type} (B : ι → Set X) (I : X.IdealSheafData) (hB : ∀ n, IsClosed (B n))
    (hfin : {n | (B n).Nonempty}.Finite) (x : X) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I y := by
  classical
  obtain ⟨hreg, m, z, hspan, hdim, ⟨σ, hσ, hcol⟩, ⟨UI, f, hxUI, hf, hIU⟩, hsupp⟩ := hx
  have hz : ∀ i, ∃ (V : X.Opens) (hxV : x ∈ V) (a : Γ(X, V)), X.presheaf.germ V x hxV a = z i :=
    fun i => TopCat.Presheaf.exists_germ_eq X.presheaf (z i)
  choose V hxV a ha using hz
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUsub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (UI.1 : Set X) ∩ ⋂ i, (V i : Set X) from ⟨hxUI, Set.mem_iInter.mpr hxV⟩)
    (UI.1.isOpen.inter (isOpen_iInter_of_finite fun i => (V i).isOpen))
  have hUV : ∀ i, U ≤ V i := fun i y hy => Set.mem_iInter.mp (hUsub hy).2 i
  have hUI : (U : Set X) ⊆ UI.1 := fun y hy => (hUsub hy).1
  set a' : Fin m → Γ(X, U) := fun i => X.presheaf.map (homOfLE (hUV i)).op (a i) with ha'
  have hga : ∀ (y : X) (hy : y ∈ U) i,
      X.presheaf.germ U y hy (a' i) = X.presheaf.germ (V i) y (hUV i hy) (a i) :=
    fun y hy i => X.presheaf.germ_res_apply (homOfLE (hUV i)) y hy (a i)
  let _ : Algebra k Γ(X, U) :=
    ((s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := _root_.Desingularization.FunctorialResolution.OpennessOfRegularLocus.finiteType_sections_of_locallyOfFiniteType s hU
  have hAN : IsNoetherianRing Γ(X, U) := Algebra.FiniteType.isNoetherianRing k _
  have := hU.isOpenImmersion_fromSpec
  let φ : PrimeSpectrum Γ(X, U) → X := fun q => hU.fromSpec q
  have hφc : Continuous φ := hU.fromSpec.continuous
  have hφe : Topology.IsOpenEmbedding φ := hU.fromSpec.isOpenEmbedding
  have hφU : ∀ q, φ q ∈ U := by
    intro q
    have := Set.mem_range_self (f := hU.fromSpec) q
    rw [hU.range_fromSpec] at this
    exact this
  have hunit : ∀ (q : PrimeSpectrum Γ(X, U)) (i : Fin m),
      IsUnit (X.presheaf.germ U (φ q) (hφU q) (a' i)) ↔ a' i ∉ q.asIdeal :=
    fun q i => (X.mem_basicOpen (a' i) _ (hφU q)).symm.trans (_root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.fromSpec_mem_basicOpen_iff hU q (a' i))
  set p := hU.primeIdealOf ⟨x, hxU⟩ with hpdef
  have hpx : φ p = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  have hzx : (fun i => algebraMap Γ(X, U) (X.presheaf.stalk x) (a' i)) = z :=
    funext fun i => (hga x hxU i).trans (ha i)
  obtain ⟨N, hNo, hpN, hN⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_nbhd_regular_parameters_extend (k := k) p (X.presheaf.stalk x) a' (by rw [hzx]; exact hspan) hdim
  have hcolN : ∀ n, ∃ W : Set (PrimeSpectrum Γ(X, U)), IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W,
      (φ q ∈ B n → x ∈ B n) ∧
        ∀ hn : x ∈ B n, (φ q ∈ B n ↔ a' (σ ⟨n, hn⟩) ∈ q.asIdeal) := by
    intro n
    by_cases hn : x ∈ B n
    · have hgen : ∀ q, q ⤳ p →
          (q ∈ φ ⁻¹' B n ↔ q ∈ PrimeSpectrum.zeroLocus ({a' (σ ⟨n, hn⟩)} : Set Γ(X, U))) := by
        intro q hq
        have hsp : φ q ⤳ x := hpx ▸ hq.map hφc
        rw [Set.mem_preimage, hcol ⟨n, hn⟩ (φ q) hsp, PrimeSpectrum.mem_zeroLocus,
          Set.singleton_subset_iff, ← ha (σ ⟨n, hn⟩), ← hga x hxU,
          TopCat.Presheaf.germ_stalkSpecializes_apply, hunit q, not_not]
        rfl
      obtain ⟨W, hWo, hpW, hW⟩ :=
        _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_mem_iff_of_generizations ((hB n).preimage hφc) (PrimeSpectrum.isClosed_zeroLocus _) hgen
      refine ⟨W, hWo, hpW, fun q hq => ⟨fun _ => hn, fun hn' => ?_⟩⟩
      have := hW q hq
      rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at this
      exact this
    · refine ⟨φ ⁻¹' (B n)ᶜ, (hB n).isOpen_compl.preimage hφc,
        by show φ p ∉ B n; rw [hpx]; exact hn, fun q hq => ⟨fun h => absurd h hq, fun h => absurd h hn⟩⟩
  choose Wc hWco hpWc hWc using hcolN
  set F := hfin.toFinset with hF
  have hCcl : IsClosed (⋃ n ∈ F, B n) := isClosed_biUnion_finset fun n _ => hB n
  obtain ⟨WI, hWIo, hpWI, hWI⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_inter_subset_of_generizations (Z := φ ⁻¹' (I.support : Set X))
    (C := φ ⁻¹' (⋃ n ∈ F, B n)) (I.support.isClosed.preimage hφc)
    (hCcl.preimage hφc) (y₀ := p) (fun q hq hqI => by
      have hsp : φ q ⤳ x := hpx ▸ hq.map hφc
      obtain ⟨n, hn⟩ := hsupp _ hsp hqI
      exact Set.mem_biUnion (hfin.mem_toFinset.mpr ⟨_, hn⟩) hn)
  set W' := (N ∩ ⋂ n ∈ F, Wc n) ∩ WI with hW'
  have hW'o : IsOpen W' := (hNo.inter (isOpen_biInter_finset fun n _ => hWco n)).inter hWIo
  have hpW' : p ∈ W' := ⟨⟨hpN, Set.mem_iInter₂.mpr fun n _ => hpWc n⟩, hpWI⟩
  have hWc' : ∀ q ∈ W', ∀ n, (φ q ∈ B n → x ∈ B n) ∧
      ∀ hn : x ∈ B n, (φ q ∈ B n ↔ a' (σ ⟨n, hn⟩) ∈ q.asIdeal) := by
    intro q hq n
    by_cases hnF : n ∈ F
    · exact hWc n q (Set.mem_iInter₂.mp hq.1.2 n hnF)
    · have hne : ¬ (B n).Nonempty := fun h => hnF (hfin.mem_toFinset.mpr h)
      exact ⟨fun h => absurd ⟨_, h⟩ hne, fun h => absurd ⟨_, h⟩ hne⟩
  have hWopen : IsOpen (φ '' W') := hφe.isOpenMap _ hW'o
  refine ⟨φ '' W', hWopen, ⟨p, hpW', hpx⟩, ?_⟩
  rintro _ ⟨q, hqW', rfl⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (φ q)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨φ q, hφU q⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (φ q)) q.asIdeal :=
    hU.isLocalization_stalk' q (hφU q)
  have : IsNoetherianRing (X.presheaf.stalk (φ q)) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl _ hAN
  obtain ⟨d, w, e, he, hwe, hspanq, hdimq⟩ := hN q hqW'.1.1 (X.presheaf.stalk (φ q))
  have hregq : IsRegularLocalRing (X.presheaf.stalk (φ q)) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← hspanq, hdimq]
    have hr : Set.range w = ↑(Finset.univ.image w) := by simp
    rw [hr]
    have h1 := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le (Finset.univ.image w)
    have h2 : (Finset.univ.image w).card ≤ d := Finset.card_image_le.trans (by simp)
    exact_mod_cast h1.trans h2
  have hxn : ∀ n : {n // φ q ∈ B n}, x ∈ B n.1 := fun n => (hWc' q hqW' n.1).1 n.2
  have hmem : ∀ n : {n // φ q ∈ B n}, a' (σ ⟨n.1, hxn n⟩) ∈ q.asIdeal :=
    fun n => ((hWc' q hqW' n.1).2 (hxn n)).mp n.2
  refine ⟨hregq, d, w, hspanq, hdimq, ⟨fun n => e ⟨σ ⟨n.1, hxn n⟩, hmem n⟩, ?_, ?_⟩,
    ⟨UI, f, hUI (hφU q), hf, hIU⟩, ?_⟩
  · intro n1 n2 h
    have h1 := he h
    have h2 : σ ⟨n1.1, hxn n1⟩ = σ ⟨n2.1, hxn n2⟩ := congrArg Subtype.val h1
    have h3 := hσ h2
    have h4 : n1.1 = n2.1 := by simpa using congrArg Subtype.val h3
    exact Subtype.ext h4
  · intro n y' h
    obtain ⟨q', hq'W', rfl⟩ := h.mem_open hWopen ⟨q, hqW', rfl⟩
    rw [hwe]
    change _ ↔ ¬IsUnit (X.presheaf.stalkSpecializes h
      (X.presheaf.germ U (φ q) (hφU q) (a' (σ ⟨n.1, hxn n⟩))))
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, hunit q', not_not]
    exact (hWc' q' hq'W' n.1).2 (hxn n)
  · intro y' h hy'I
    obtain ⟨q', hq'W', rfl⟩ := h.mem_open hWopen ⟨q, hqW', rfl⟩
    have hmemC := hWI ⟨hy'I, hq'W'.2⟩
    obtain ⟨n, -, hn⟩ := Set.mem_iUnion₂.mp hmemC
    exact ⟨n, hn⟩

end

end Desingularization.FunctorialResolution.RegularParameterNeighborhoods.NormalCrossingsNeighborhoods
