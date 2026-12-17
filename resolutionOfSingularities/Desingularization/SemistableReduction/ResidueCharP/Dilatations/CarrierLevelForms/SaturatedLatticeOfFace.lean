import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ValuationOfMonomialProducts
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem existsSaturatedLatticeOfFace : ExistsSaturatedLatticeOfFace.{u} := by
  intro kk _ g B L r m t hm F' hF
  classical
  let M : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {a | ∃ c : L.E, (c, a) ∈ F'}
      zero_mem' := ⟨1, hF.2.1⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
        exact ⟨c * c', (hF.2.2 _ (hF.1 hc) _ (hF.1 hc')).2 ⟨hc, hc'⟩⟩ }
  suffices h : M.FG ∧ (∀ g' ∈ AddSubgroup.closure (M : Set (Fin r → ℤ)), ∀ n : ℕ, 0 < n → n • g' ∈ M → g' ∈ M) by
    obtain ⟨r', lam, Q, hfg, hsat, hcl, h1, h2, h3, h4⟩ := exists_saturated_lattice_embedding_of_fg_saturated M h.1 h.2
    refine ⟨r', lam, Q, hfg, hsat, hcl, fun q hq => h1 _ ⟨q.1, hq⟩, fun v hv => ?_, fun q hq q' hq' => h3 _ ⟨q.1, hq⟩ _ ⟨q'.1, hq'⟩,
      fun q hq q' hq' => h4 _ ⟨q.1, hq⟩ _ ⟨q'.1, hq'⟩⟩
    obtain ⟨a, ⟨c, hc⟩, rfl⟩ := h2 v hv
    exact ⟨(c, a), hc, rfl⟩
  rcases faceCutOutByPoint kk g B L r m t hm F' hF with hall | ⟨τ, h1, h2⟩
  · have htop : ∀ a, a ∈ M := by
      intro a
      obtain ⟨n, hn⟩ := MonomialResidues.exists_pow_mul_inv_neg_mem_polytopeMonoid (L := L) (t := t) (q := ((1 : L.E), -a)) one_ne_zero
      have hn' : (L.subfieldUniformizer ^ n, a) ∈ polytopeMonoid L t := by simpa using hn
      refine ⟨L.subfieldUniformizer ^ n, ?_⟩
      rw [hall]
      exact ⟨hn', pow_ne_zero n (fun h => L.ne (congrArg Subtype.val h))⟩
    refine ⟨?_, fun g' _ _ _ _ => htop g'⟩
    have : M = ⊤ := eq_top_iff.2 fun a _ => htop a
    rw [this]
    exact AddMonoid.fg_def.1 (AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance))
  · have hchar : ∀ a, a ∈ M ↔ ∃ c : L.E, c ≠ 0 ∧ (∀ s, g.vE (c : g.Eb) * valuationProdPow g (t s) a ≤ 1) ∧ g.vE (c : g.Eb) * valuationProdPow g τ a = 1 := by
      intro a
      constructor
      · rintro ⟨c, hc⟩
        have hq := hF.1 hc
        refine ⟨c, hq.2, fun s => ?_, ?_⟩
        · have := hq.1 s
          rwa [valuation_mul_prod_pow_eq (L := L)] at this
        · have := (h2 _ hq).1 hc
          rwa [twistedNorm, valuation_mul_prod_pow_eq (L := L)] at this
      · rintro ⟨c, hc0, hs, hτ⟩
        have hq : ((c, a) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
          refine ⟨fun s => ?_, hc0⟩
          show g.vE _ ≤ 1
          rw [valuation_mul_prod_pow_eq (L := L)]
          exact hs s
        exact ⟨c, (h2 _ hq).2 (by rw [twistedNorm, valuation_mul_prod_pow_eq (L := L)]; exact hτ)⟩
    refine ⟨addSubmonoid_fg_of_face_exponents L t τ M hchar, ?_⟩
    intro g' hg' n hn hng
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_sub_of_mem_closure M g' hg'
    obtain ⟨cx, hcx0, -, hcxτ⟩ := (hchar x).1 hx
    obtain ⟨cy, hcy0, -, hcyτ⟩ := (hchar y).1 hy
    obtain ⟨ca, -, hcas, hcaτ⟩ := (hchar _).1 hng
    have hB0 : g.vE (cy : g.Eb) ≠ 0 := (map_ne_zero _).2 (fun h => hcy0 (Subtype.ext h))
    have hxy : valuationProdPow g τ x = valuationProdPow g τ (x - y) * valuationProdPow g τ y := by
      rw [← valuationProdPow_add, sub_add_cancel]
    have hc : g.vE ((cx / cy : L.E) : g.Eb) = g.vE (cx : g.Eb) / g.vE (cy : g.Eb) := by
      rw [Subfield.coe_div, map_div₀]
    have e1 : g.vE (cx : g.Eb) * valuationProdPow g τ (x - y) = g.vE (cy : g.Eb) := by
      calc g.vE (cx : g.Eb) * valuationProdPow g τ (x - y)
          = g.vE (cx : g.Eb) * valuationProdPow g τ (x - y) * (g.vE (cy : g.Eb) * valuationProdPow g τ y) := by rw [hcyτ, mul_one]
        _ = g.vE (cy : g.Eb) * (g.vE (cx : g.Eb) * (valuationProdPow g τ (x - y) * valuationProdPow g τ y)) := by ring
        _ = g.vE (cy : g.Eb) := by rw [← hxy, hcxτ, mul_one]
    have e2 : g.vE (cx : g.Eb) / g.vE (cy : g.Eb) * valuationProdPow g τ (x - y) = 1 := by
      rw [div_mul_eq_mul_div, e1, div_self hB0]
    have e3 : g.vE (ca : g.Eb) = (g.vE (cx : g.Eb) / g.vE (cy : g.Eb)) ^ n := by
      have hG : valuationProdPow g τ (x - y) ^ n ≠ 0 := pow_ne_zero _ (valuationProdPow_ne_zero _ _)
      refine mul_right_cancel₀ hG ?_
      rw [← valuationProdPow_nsmul, hcaτ, valuationProdPow_nsmul, ← mul_pow, e2, one_pow]
    refine (hchar _).2 ⟨cx / cy, div_ne_zero hcx0 hcy0, fun s => ?_, by rw [hc]; exact e2⟩
    rw [hc, ← pow_le_one_iff_of_nonneg zero_le hn.ne', mul_pow, ← e3, ← valuationProdPow_nsmul]
    exact hcas s

end Desingularization.SemistableReduction.LevelIdeals
