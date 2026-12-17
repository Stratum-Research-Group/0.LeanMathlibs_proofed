import LargeCharacteristic.Stage.LevelSuccessor

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}
variable {st : AffineStage R r} {FF : ℤ → Ideal st.algebra} {e : Fin r → ℕ}
  {st' : AffineStage R (r + 1)}

theorem levelSucc_S5 (hst' : IsLevelSuccessor st FF e st') (hgood : IsLevelSuccessorGood st e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤)
    (heven : ∀ j, Even (e j)) (hodd : ∀ i, Odd i → FF i ≤ FF (i + 1))
    (hK : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ j, st.tauElem j ∈ q →
      ∀ (i : ℤ) (x : st.algebra) (l : Fin r → ℤ), x ∈ FF i →
        (x : Laurent R r).IsHomogeneousOfDegree l → Odd (l j) →
        ∃ s : st.algebra, s ∉ q ∧ s * x ∈ Ideal.span {st.tauElem j} * FF (i - e j)) :
    st'.S5 := by
  intro q' _ hpt j hj l' g hg hoddl
  rw [← Fin.snoc_init_self l'] at hg hoddl
  obtain ⟨h, hF, heq⟩ := levelSucc_eq_levelShift hst' hg
  set l := Fin.init l'
  set c := l' (Fin.last r)
  set x : st.algebra := ⟨_, h⟩ with hx_def
  set i := ∑ j, (e j : ℤ) * l j - c with hi_def
  have hsumeven : Even (∑ j, (e j : ℤ) * l j) :=
    Finset.even_sum _ fun j _ => (Int.even_coe_nat _ |>.2 (heven j)).mul_right _
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last] at hoddl
    have hoddi : Odd i := by
      rw [hi_def]
      exact hsumeven.sub_odd hoddl
    have hx1 : x ∈ FF (i + 1) := hodd i hoddi hF
    have hx2 : x ∈ FF (i + 1 - ((1 : ℕ) : ℤ)) := by simpa using hF
    have hgeq : g = levelElem hst' hhom x hx2 := Subtype.ext (by
      rw [heq]
      change _ = levelShift e _ _
      congr 1
      simp)
    rw [hgeq, ← levelElem_mul_tau_pow hst' hhom x hx1 1 hx2, pow_one, map_mul]
    exact Ideal.mem_span_singleton'.2 ⟨_, rfl⟩
  | cast j0 =>
    rw [Fin.snoc_castSucc] at hoddl
    have hτ : st.tauElem j0 ∈ FF (e j0) := levelSucc_tau_mem hst' j0
    have hτ' : st'.tauElem (Fin.castSucc j0) = levelElem hst' hhom _ hτ :=
      Subtype.ext (levelSucc_tau_castSucc_coe j0)
    set q := q'.comap (levelBase hst' hhom h0)
    have hq : st.IsPoint q := levelBase_comap_isPoint hst' hhom h0 hgood q' hpt
    have : q.IsPrime := hq.1
    have hτq : st.tauElem j0 ∈ q := by
      rw [Ideal.mem_comap, levelBase_eq_levelElem_mul hst' hhom h0 _ (e j0) hτ, ← hτ']
      exact Ideal.mul_mem_right _ _ hj
    obtain ⟨s, hs, hsx⟩ := hK q hq j0 hτq i x l hF (Laurent.monomial_isHomogeneousOfDegree _ _) hoddl
    obtain ⟨z, hz, hzx⟩ := Ideal.mem_span_singleton_mul.1 hsx
    have hkey : levelBase hst' hhom h0 s * g =
        st'.tauElem (Fin.castSucc j0) * levelElem hst' hhom z hz := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, levelBase_coe, heq, hτ']
      change levelShift e 0 _ * levelShift e i _ = levelShift e (e j0) _ * levelShift e (i - e j0) _
      rw [levelShift_mul, levelShift_mul, zero_add, add_sub_cancel]
      congr 1
      change _ = ((st.tauElem j0 * z : st.algebra) : Laurent R r)
      rw [hzx]
      rfl
    have hu : levelBase hst' hhom h0 s ∈ q'.primeCompl := hs
    obtain ⟨u, hu'⟩ := IsLocalization.map_units (Localization.AtPrime q') ⟨_, hu⟩
    refine Ideal.mem_span_singleton'.2 ⟨(↑u⁻¹ : Localization.AtPrime q') *
      algebraMap _ _ (levelElem hst' hhom z hz), ?_⟩
    have h2 := congrArg (algebraMap st'.algebra (Localization.AtPrime q')) hkey
    rw [map_mul, map_mul] at h2
    have h3 : algebraMap st'.algebra (Localization.AtPrime q') g =
        ↑u⁻¹ * (↑u * algebraMap st'.algebra (Localization.AtPrime q') g) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [h3, hu', h2]
    ring

end LargeCharacteristic

end
