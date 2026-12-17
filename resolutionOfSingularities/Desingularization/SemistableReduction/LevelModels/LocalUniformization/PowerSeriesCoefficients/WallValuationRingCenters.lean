import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ValuationSubalgebraComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DescentIdeals
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma isOpenSubspace_self (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) :
    IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

lemma pow_div_mem_of_mem_wallValuationRings (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf vk A.K} (hμ : μ ≠ 0) (hM : 0 < M) (hb : A.IsStableIdeal b) {R₀ Rc : Subalgebra vk.integer A.K}
    (hR₀ : R₀ ∈ wallQuotientOpen A N M a b) (hRc : Rc ∈ A.variety) (hloc : IsLocalSubalgebra R₀) (hd : Dominates R₀ Rc) {t : A.K}
    (ht : t ∈ A.F.π Rc) {O : Subalgebra vk.integer B.K} (hO : O ∈ wallValuationRings A B i μ M a b R₀) :
    i t ^ N / μ ∈ O := by
  obtain ⟨hOv, hle, -, hsp⟩ := hO
  have hXv : IsSeparatedVariety A.variety := A.F.var
  obtain ⟨-, -, T, hTf, ⟨f0, hf0T, hf00⟩, hbT⟩ := hI.at_pt (isOpenSubspace_self hV hXv) hb.1.1 hRc
  have hpb : pullback A.variety b R₀ = span R₀ (b Rc) := hI.pull_at hXv hRc hloc hd
  have hTne : (i '' T).Nonempty := ⟨i f0, f0, hf0T, rfl⟩
  obtain ⟨g, ⟨y0, hy0T, rfl⟩, hg⟩ := (hB.val hOv).2.2 (i '' T) (hTf.image _) hTne
  have hy0 : i y0 ≠ 0 := by
    intro h0
    have : i f0 ∈ span O {i y0} := by rw [← hg]; exact mem_span_of_mem ⟨f0, hf0T, rfl⟩
    rw [h0, mem_span_singleton] at this
    obtain ⟨r, -, hr⟩ := this
    rw [mul_zero] at hr
    exact hf00 ((map_eq_zero_iff i i.toRingHom.injective).mp hr)
  have htπ : t ∈ A.boundaryIdeal R₀ := mem_span_of_mem ⟨Rc, hRc, hd, ht⟩
  have hy0b : y0 ∈ pullback A.variety b R₀ := by
    rw [hpb, hbT]
    exact mem_span_of_mem (mem_span_of_mem hy0T)
  have hprod : t ^ (N * M) * y0 ∈ pullback A.variety a R₀ := by
    apply hR₀.2.2
    refine mem_span_of_mem ⟨t ^ (N * M), ?_, y0, hy0b, rfl⟩
    exact Submodule.pow_mem_pow _ (Submodule.subset_span htπ) _
  have h1 : i (t ^ (N * M) * y0) ∈ span O ((fun y => μ ^ M * i y) '' pullback A.variety b R₀) := by
    rw [← hsp]; exact mem_span_of_mem ⟨_, hprod, rfl⟩
  have h4 : span O (i '' b Rc) ⊆ span O (i '' T) := by
    unfold span
    intro x hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨z, hz, rfl⟩
    rw [hbT] at hz
    exact map_mem_span_image i (hd.1.trans hle) hz
  have h2 : span O ((fun y => μ ^ M * i y) '' pullback A.variety b R₀) ⊆ span O {μ ^ M * i y0} := by
    unfold span
    intro x hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨y, hy, rfl⟩
    rw [hpb] at hy
    have hy' : i y ∈ span O {i y0} := by
      rw [← hg]; exact h4 (map_mem_span_image i hle hy)
    obtain ⟨r, hr, he⟩ := mem_span_singleton.mp hy'
    exact mem_span_singleton.mpr ⟨r, hr, by show μ ^ M * i y = _; rw [he]; ring⟩
  obtain ⟨o, ho, he⟩ := mem_span_singleton.mp (h2 h1)
  apply mem_of_pow_mem hOv hM
  have hμM : μ ^ M ≠ 0 := pow_ne_zero _ hμ
  have e : (i t ^ N / μ) ^ M = o := by
    rw [map_mul, map_pow] at he
    rw [div_pow, ← pow_mul, div_eq_iff hμM]
    apply mul_right_cancel₀ hy0
    rw [he]; ring
  rw [e]; exact ho

lemma exists_center_of_mem_wallValuationRings (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf vk A.K} (hc : IsCubeInOneVariable A B i μ N) (hM : 0 < M) (hb : A.IsStableIdeal b) {R₀ Rc : Subalgebra vk.integer A.K}
    (hR₀ : R₀ ∈ wallQuotientOpen A N M a b) (hRc : Rc ∈ A.variety) (hloc : IsLocalSubalgebra R₀) (hd : Dominates R₀ Rc) {t : A.K}
    (ht : A.F.π Rc = span Rc {t}) {O : Subalgebra vk.integer B.K} (hO : O ∈ wallValuationRings A B i μ M a b R₀) :
    ∃ R'' ∈ B.variety, Dominates O R'' ∧ i t ∈ B.F.π R'' ∧ μ ∈ R'' ∧
      ∃ Rx ∈ A.variety, Rx ∈ spec Rc ∧ Dominates R'' (Rx.map (i.restrictScalars vk.integer)) ∧ Dominates (O.comap (i.restrictScalars vk.integer)) Rx := by
  have hμ : μ ≠ 0 := hc.indep.ne_zero ()
  have hXv : IsSeparatedVariety A.variety := A.F.var
  have hOv := hO.1
  have hle := hO.2.1
  have hO'l : IsLocalSubalgebra (O.comap (i.restrictScalars vk.integer)) := (hB.val (isValuationSubalgebra_comap i hOv)).1
  obtain ⟨Rx, ⟨hRxs, hdx⟩, -⟩ := hB.centre hO'l (hd.1.trans hle)
  obtain ⟨hRxX, hRcRx⟩ := (hV.gen hXv hRc).mp hRxs
  have hπx : A.F.π Rx = span Rx (A.F.π Rc) := hI.gen hXv A.F.idl hRc hRxX hRcRx
  have htRc : t ∈ A.F.π Rc := by rw [ht]; exact mem_span_of_mem rfl
  have htRx : t ∈ A.F.π Rx := by rw [hπx]; exact mem_span_of_mem htRc
  have hπxt : A.F.π Rx ⊆ span Rx {t} := by rw [hπx, ht]; exact span_span_subset hRcRx
  have htN := pow_div_mem_of_mem_wallValuationRings hB hV hI hμ hM hb hR₀ hRc hloc hd htRc hO
  let C0 : Subalgebra vk.integer B.K := Algebra.adjoin vk.integer (((Rx.map (i.restrictScalars vk.integer) : Subalgebra vk.integer B.K) : Set B.K) ∪
    Set.range (fun _ : Unit => μ) ∪ ⋃ a : Unit, (fun f => i f / (fun _ : Unit => μ) a) ''
      idealPow A.F.π ((fun _ : Unit => N) a) Rx)
  have hC0 : C0 ≤ O := by
    rw [Algebra.adjoin_le_iff]
    rintro x ((hx | ⟨_, rfl⟩) | hx)
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hx
      exact hdx.1 hy
    · exact hO.2.2.1
    · obtain ⟨_, f, hf, rfl⟩ := Set.mem_iUnion.mp hx
      have hf' : f ∈ span Rx {t ^ N} := by
        have hle' : Submodule.span Rx (A.F.π Rx) ≤ Submodule.span Rx {t} := Submodule.span_le.mpr hπxt
        have h5 := pow_le_pow_left' hle' N hf
        rw [Submodule.span_pow, Set.singleton_pow] at h5
        exact h5
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hf'
      show i (r * t ^ N) / μ ∈ O
      rw [map_mul, mul_div_assoc, map_pow]
      exact O.mul_mem (hdx.1 hr) htN
  have hC : GlobalPrincipalization.normalization C0 ≤ O := normalization_le_of_isValuationSubalgebra hB hOv hC0
  obtain ⟨R'', ⟨hR''s, hdO⟩, -⟩ := hB.centre (hB.val hOv).1 hC
  have hmapR : ∀ x ∈ Rx.map (i.restrictScalars vk.integer), x ∈ R'' := fun x hx =>
    le_of_mem_spec hR''s (le_normalization C0 (Algebra.subset_adjoin (Or.inl (Or.inl hx))))
  have hdom : Dominates R'' (Rx.map (i.restrictScalars vk.integer)) := by
    refine ⟨hmapR, ?_⟩
    rintro x ⟨hx, hxu⟩
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hx
    have hyn : y ∈ nonunitsIn (O.comap (i.restrictScalars vk.integer)) := hdx.2 ⟨hy, fun h => hxu ((isUnitIn_map_iff i).mpr h)⟩
    refine ⟨hmapR _ hx, fun hu => hyn.2 ((isUnitIn_comap_iff i).mpr ?_)⟩
    exact ⟨hdO.1 hu.1, hu.2.1, hdO.1 hu.2.2⟩
  have hR''X : R'' ∈ B.variety := by
    show R'' ∈ B.F.X
    rw [hc.X_eq]
    exact ⟨Rx, hRxX, hdom, hR''s⟩
  refine ⟨R'', hR''X, hdO, ?_, le_of_mem_spec hR''s (le_normalization C0 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))),
    Rx, hRxX, hRxs, hdom, hdx⟩
  rw [hc.π_eq R'' hR''X]
  exact mem_span_of_mem ⟨Rx, hRxX, hdom, t, htRx, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
