import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.CaratheodoryRepresentation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainMaximizationDefs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Exchange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.MeetCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ProjectiveAtlas
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainMaximization
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_max_independent_representation {b : Submonoid M → (M →* Multiplicative ℕ)} {D : Finset (Submonoid M)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    (hD : ∀ G ∈ D, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤) (N : ℕ) {u : M →* Multiplicative ℕ} {t₀ : Submonoid M → ℚ}
    (h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t₀) :
    ∃ ts, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u ts ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D ts) ∧
      ∀ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N ts := by
  classical
  let Q : Finset (Submonoid M) → Prop := fun S => ∃ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t = S ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b S
  let P := D.powerset.filter Q
  let tS : Finset (Submonoid M) → (Submonoid M → ℚ) := fun S => if h : Q S then h.choose else 0
  have htS : ∀ S, Q S → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u (tS S) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D (tS S) = S ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b S := by
    intro S hS
    simp only [tS, dif_pos hS]
    exact hS.choose_spec
  have hmemP : ∀ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t ∈ P := fun t ht hI =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), t, ht, rfl, hI⟩
  have hPne : P.Nonempty := by
    obtain ⟨t1, h1, h2, _⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.caratheodory_representation hb hD N _ t₀ h₀ rfl
    exact ⟨_, hmemP t1 h1 h2⟩
  obtain ⟨S, hSP, hmax⟩ := Finset.exists_max_image P (fun S => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N (tS S)) hPne
  have hQ : Q S := (Finset.mem_filter.1 hSP).2
  obtain ⟨r1, r2, r3⟩ := htS S hQ
  refine ⟨tS S, r1, by rw [r2]; exact r3, fun t ht hI => ?_⟩
  have hm := hmemP t ht hI
  obtain ⟨q1, q2, q3⟩ := htS _ (Finset.mem_filter.1 hm).2
  have : t = tS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.representation_unique_of_independent ht q1 q2.symm hI
  rw [this]
  exact hmax _ hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_value_eq_of_chain (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)}
    (hU : ∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) {D : Finset (Submonoid M)}
    (hD : ∀ G ∈ D, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤) (N : ℕ) {u : M →* Multiplicative ℕ} {ts : Submonoid M → ℚ}
    (hts : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u ts) (hch : ∀ F ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D ts, ∀ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D ts, F ≤ G ∨ G ≤ F) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).correction N u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N ts := by
  classical
  set S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D ts with hS
  have hSc : S ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains := ⟨fun F hF => hD F (Finset.filter_subset _ _ hF), hch⟩
  let tl : ℕ → ℚ := fun j => ∑ G ∈ S, if _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G = j then ts G else 0
  have htl : ∀ F ∈ S, tl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) = ts F := by
    intro F hF
    simp only [tl]
    rw [Finset.sum_eq_single F]
    · simp
    · intro G hG hGF
      rw [if_neg]
      exact fun h => hGF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_injOn hM hSc hG hF h)
    · exact fun h => absurd hF h
  have hpos : ∀ F ∈ S, 0 < ts F := fun F hF => (Finset.mem_filter.1 hF).2
  have hdec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u (S, tl) := by
    refine ⟨hSc, ⟨fun j hj => ?_, fun j => ?_⟩, fun j hj => ?_, fun m => ?_⟩
    · refine Finset.sum_eq_zero fun G hG => ?_
      rw [if_neg]
      rintro rfl
      exact hj (Finset.mem_image_of_mem _ hG)
    · exact Finset.sum_nonneg fun G _ => by split_ifs; exact hts.1 G; exact le_rfl
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hj
      show 0 < tl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F)
      rw [htl F hF]; exact hpos F hF
    · show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b S).support (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b S m j : ℤ) : ℚ)) tl
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval hM b hSc, hts.2.2 m, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_positiveSupport hts.1]
      exact Finset.sum_congr rfl fun F hF => by rw [htl F hF, mul_comm]
  have hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u = (S, tl) := (hU u).unique (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition_of_exists (hU u).exists) hdec
  have hc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u).1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains := by rw [hloc]; exact hSc
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_value_eq_sum hM b N u hc, hloc]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_positiveSupport hts.1]
  exact Finset.sum_congr rfl fun F hF => by simp only; rw [htl F hF, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chain_representation_maximizes : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainRepresentationMaximizes.{u} := by
  intro M _ hM b hb hU
  classical
  have hFG : Monoid.FG M := hM.2.2.1
  have hfin : {F : Submonoid M | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F ∧ F ≠ ⊤}.Finite :=
    Set.Finite.subset (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.finite_kernel_faces hFG) (fun F (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F ∧ F ≠ ⊤) => h.1)
  set D := hfin.toFinset with hD_def
  have hD : ∀ G, G ∈ D ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤ := fun G => by rw [hD_def, Set.Finite.mem_toFinset]; rfl
  have hD' : ∀ G ∈ D, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤ := fun G h => (hD G).1 h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.thresholdExponent b D, fun N hN u T t hT hrep => ?_⟩
  have hTD : T ⊆ D := fun G hG => (hD G).2 ⟨(hT G hG).1, (hT G hG).2.1⟩
  let t₀ : Submonoid M → ℚ := fun G => if G ∈ T then t G else 0
  have hsumT : ∀ f : Submonoid M → ℚ, ∑ G ∈ D, t₀ G * f G = ∑ G ∈ T, t G * f G := by
    intro f; simp only [t₀, ite_mul, zero_mul]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hTD]
  have h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t₀ := by
    refine ⟨fun G => ?_, fun G hG => ?_, fun m => ?_⟩
    · simp only [t₀]; split_ifs with h
      · exact (hT G h).2.2.le
      · exact le_rfl
    · simp only [t₀]; rw [if_neg (fun h => hG (hTD h))]
    · rw [hsumT (fun G => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ))]; exact hrep m
  have hV₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t₀ = ∑ G ∈ T, t G * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G := hsumT _
  obtain ⟨ts, hts, hI, hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_max_independent_representation hb hD' N h₀
  have hch : ∀ F ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D ts, ∀ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D ts, F ≤ G ∨ G ≤ F := by
    intro F hF G hG
    by_contra hc
    push_neg at hc
    obtain ⟨t', h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exchange_increases_value hFG hb hU hD hN hts hF hG hc.1 hc.2
    obtain ⟨t'', g1, g2, g3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.caratheodory_representation hb hD' N _ t' h1 rfl
    have := hmax t'' g1 g2
    linarith
  have hβ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlas_value_eq_of_chain hFG hU hD' N hts hch
  have hle : ∀ t', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t' ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).correction N u := by
    intro t' h'
    obtain ⟨t'', g1, g2, g3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.caratheodory_representation hb hD' N _ t' h' rfl
    rw [hβ]; exact g3.trans (hmax t'' g1 g2)
  refine ⟨by rw [← hV₀]; exact hle t₀ h₀, fun hTc => ?_⟩
  have hex : ∃ F ∈ T, ∃ G ∈ T, ¬ F ≤ G ∧ ¬ G ≤ F := by
    by_contra hc
    push_neg at hc
    exact hTc ⟨fun F hF => ⟨(hT F hF).1, (hT F hF).2.1⟩, fun F hF G hG => by
      by_cases h : F ≤ G
      · exact Or.inl h
      · exact Or.inr (hc F hF G hG h)⟩
  obtain ⟨F, hF, G, hG, hFG', hGF⟩ := hex
  have hsupp : ∀ K ∈ T, K ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t₀ := fun K hK =>
    Finset.mem_filter.2 ⟨hTD hK, by simp only [t₀, if_pos hK]; exact (hT K hK).2.2⟩
  obtain ⟨t', h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exchange_increases_value hFG hb hU hD hN h₀ (hsupp F hF) (hsupp G hG) hFG' hGF
  rw [← hV₀]; exact lt_of_lt_of_le h2 (hle t' h1)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainMaximization
