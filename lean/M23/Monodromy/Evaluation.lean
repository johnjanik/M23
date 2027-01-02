import M23.Monodromy.Data

/-!
One compiled evaluation for the four completely specified finite checks.
The interpretation of a successful return value is proved separately in
the kernel. No root, label, matrix or moment is read from an external file.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Tail

theorem checked_moments : allChecks = true := by native_decide

theorem checked (i : Tail) : i.momentCheck = true := by
  have h := checked_moments
  simp only [allChecks,Bool.and_eq_true] at h
  cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

end Mathieu.LocalTails.Tail
