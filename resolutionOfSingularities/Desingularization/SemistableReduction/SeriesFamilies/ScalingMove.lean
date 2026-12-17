import Desingularization.SemistableReduction.SeriesFamilies.NormalizedBlowup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ScalingMoves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem exists_mem_rel_of_forall₂ {α β : Type*} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => by simp
  | _, _, .cons h t => by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons.2 (Or.inl rfl), h⟩
    · obtain ⟨a, ha, h'⟩ := exists_mem_rel_of_forall₂ t b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

theorem mapsToUnitMultiple_of_mem_monomials (hK : CoeffPreservationProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (y : Subalgebra k K) (τ₀ : SeriesAlgHom k K σ) (hmove : IsDeformation τ₀) (hpt : IsPoint y) (hkeep : PreservesCoeffs τ₀ y) {g0 : K}
    (hπ : π y = Desingularization.LogRegularModels.spanIn y {g0}) (hg0 : g0 ∈ y) (hg0ne : g0 ≠ 0) (hc : HasCoeffsIn (Desingularization.LogRegularModels.spanIn y {g0}) (τ₀ g0)) :
    ∀ m ∈ Desingularization.LogRegularModels.monomials π y, MapsToUnitMultiple y τ₀ m := by
  have hsub : π y ⊆ y := by
    rw [hπ]
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    exact y.mul_mem hr hg0
  have hrad : Desingularization.LogRegularModels.spanIn y {g0} ⊆ Desingularization.LogRegularModels.radical y (π y) := fun x hx =>
    ⟨hsub (by rw [hπ]; exact hx), 1, by rw [pow_one]; exact subset_spanIn (by rw [hπ]; exact hx)⟩
  rintro m ⟨hmy, hm0, hmπ⟩
  refine hK.kmono τ₀ hmove hpt hkeep hsub ⟨g0, by rw [hπ]; exact subset_spanIn rfl, hg0ne⟩ ?_ hmy hm0 hmπ
  intro f hf
  rw [hπ] at hf
  exact hasCoeffsIn_mono hrad (hK.kspan τ₀ hkeep (by rintro f rfl; exact hc) f hf)

def IsScalingMove {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (T : K') (y : Subalgebra k K) {σ : Type} (τ : K' → MvPowerSeries σ K') : Prop :=
  (∀ f ∈ y, HasCoeffsIn (y.map i : Set K') (τ (i f))) ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials π y, MapsToUnitMultiple (y.map i) τ (i m)) ∧
    MapsToUnitMultiple (⊥ : Subalgebra k K') τ T

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem isScalingMove_torus (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCF : Cubes.CubeProperties k) (hK : CoeffPreservationProperties k)
    (hT : HasTorusPresentations k) (hCh : PresentationChainWordProperties k) (hTC : CubeTorusCompatible k)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Desingularization.LogRegularModels.Dominates z (y.map i)) :
    IsScalingMove i A.uniformizerIdeal T y c.tor.τ := by
  obtain ⟨g0, ⟨hg0y, hg0ne, -⟩, hAy, -, -, -, -, R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩ :=
    exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  have htor : c.tor = B.c.tor := hT.congr (hS.loc.G_eq ▸ c.isTor) B.c.isTor
  obtain ⟨h1, h2, s0, -, h3⟩ := hTC A B i Unit (fun _ => T) (fun _ => N) hS.cube
  have hyN : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s := hS.op.1 hy
  have hEqv := (hCh.eqv_of_inv_blowup A.c A.F.var A.F.inv ⟨hS.st.1.1, hS.st.1.2.1, hS.st.2⟩).2
  have hkeep : PreservesCoeffs A.c.tor.τ y := hEqv y hyN _ (Or.inl rfl)
  have hpt : IsPoint y := isPoint_of_mem_variety hV (isNormalVariety_normalizedBlowup hN hS) hyN
  have hkπ : PreservesCoeffs A.c.tor.τ (A.F.π RA) := (hT.invIdl_iff A.c.isTor A.F.inv A.F.idl).1 A.F.πinv RA hRA
  have hc : HasCoeffsIn (Desingularization.LogRegularModels.spanIn y {g0}) (A.c.tor.τ g0) := by
    have := hkπ g0 (by rw [hg0]; exact subset_spanIn rfl)
    rw [hg0] at this
    exact hasCoeffsIn_mono (spanIn_subset_spanIn_of_le hyRA.1 subset_spanIn) this
  have hsc := mapsToUnitMultiple_of_mem_monomials hK A.uniformizerIdeal y A.c.tor.τ A.c.tor.id0 hpt hkeep hAy hg0y hg0ne hc
  rw [htor]
  refine ⟨fun f hf => ?_, fun m hm => h2 y m (hsc m hm), mapsToUnitMultiple_bot_of_expand_eq_C_mul_one_add_X (h3 ())⟩
  have := h1 f y.toSubring.toAddSubgroup (hkeep f hf)
  intro d
  have hd := this d
  rw [Subalgebra.coe_map]
  exact hd

theorem isScalingMove_of_mem_family (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCF : Cubes.CubeProperties k) (hK : CoeffPreservationProperties k)
    (hIc : IntegralClosureProperties k) (hCh : PresentationChainWordProperties k)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Desingularization.LogRegularModels.Dominates z (y.map i))
    {m' : PresentationFamily C.X} (hm' : m' ∈ c.M) {p : LocalPresentation k B.K} (hp : p ∈ m'.presentationsAt z) :
    IsScalingMove i A.uniformizerIdeal T y p.τ := by
  obtain ⟨g0, ⟨hg0y, hg0ne, -⟩, hAy, -, -, -, -, R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩ :=
    exists_principal_generator_of_dominates hB hV hI hN hCF hS hz hy hzy
  obtain ⟨mB, hmB, hrel⟩ := exists_mem_rel_of_forall₂ hS.loc.lifts m' hm'
  have hpB : p ∈ mB.presentationsAt R0 := by
    rw [← hCh.at_dom mB B.F.var hR0 (isLocalSubalgebra_of_mem_variety hB hV C.var hz) hzR0, ← hrel z hz]
    exact hp
  obtain ⟨mA, hmA, hrelA⟩ := exists_mem_rel_of_forall₂ hS.cube.lifts mB hmB
  obtain ⟨p₀, hp₀, hind, hfix⟩ := (hrelA R0 hR0).1 p hpB
  have hR0l : BirationalAlgebra.IsLocalSubalgebra R0 := isLocalSubalgebra_of_mem_variety hB hV B.F.var hR0
  have hyN : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s := hS.op.1 hy
  have hyl : BirationalAlgebra.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_variety hB hV (isNormalVariety_normalizedBlowup hN hS) hyN
  rw [hCh.at_dom mA A.F.var hRA (isLocalSubalgebra_comap i hR0l) (dominates_comap_of_dominates_map i hR0RA)] at hp₀
  have hp₀y : p₀ ∈ mA.presentationsAt y := by
    rw [hCh.at_dom mA A.F.var hRA hyl hyRA]
    exact hp₀
  have hEqv := (hCh.eqv_of_inv_blowup A.c A.F.var A.F.inv ⟨hS.st.1.1, hS.st.1.2.1, hS.st.2⟩).2
  have hkeep : PreservesCoeffs p₀.τ y := hEqv y hyN _ (Or.inr ⟨mA, hmA, hp₀y⟩)
  have hpt : IsPoint y := isPoint_of_mem_variety hV (isNormalVariety_normalizedBlowup hN hS) hyN
  have hc : HasCoeffsIn (Desingularization.LogRegularModels.spanIn y {g0}) (p₀.τ g0) := by
    have hst := A.c.πst mA hmA RA hRA p₀ hp₀ g0
      (by rw [hI.pull_self A.F.var A.F.idl hRA, hg0]; exact subset_spanIn rfl)
    rw [hI.pull_self A.F.var A.F.idl hRA, hg0] at hst
    have hN' : IsNormal y := (hB.pt hpt).2.1
    have h' : Desingularization.LogRegularModels.spanIn RA {g0} ⊆ Desingularization.LogRegularModels.integralClosureIdeal y {g0} := by
      rw [hIc.princ hN']
      exact spanIn_subset_spanIn_of_le hyRA.1 subset_spanIn
    have h'' := hIc.mono hyRA.1 h'
    rw [hIc.princ hN'] at h''
    exact hasCoeffsIn_mono h'' hst
  have hsc := mapsToUnitMultiple_of_mem_monomials hK A.uniformizerIdeal y p₀.τ p₀.id0 hpt hkeep hAy hg0y hg0ne hc
  exact ⟨fun f hf => hasCoeffsIn_map_of_induces hind (hkeep f hf), fun m hm => mapsToUnitMultiple_map_of_induces hind (hsc m hm),
    mapsToUnitMultiple_bot_of_expand_eq_C (hfix ())⟩

end Desingularization.SemistableReduction.BallFamilies.ScalingMoves
