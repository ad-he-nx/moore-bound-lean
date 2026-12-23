module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk128 : stripCertificateChunkCheck30 0 stripCertificate0 32768 = true := by
  decide +kernel

theorem stripCertificate0_chunk129 : stripCertificateChunkCheck30 0 stripCertificate0 33024 = true := by
  decide +kernel

theorem stripCertificate0_chunk130 : stripCertificateChunkCheck30 0 stripCertificate0 33280 = true := by
  decide +kernel

theorem stripCertificate0_chunk131 : stripCertificateChunkCheck30 0 stripCertificate0 33536 = true := by
  decide +kernel

theorem stripCertificate0_chunk132 : stripCertificateChunkCheck30 0 stripCertificate0 33792 = true := by
  decide +kernel

theorem stripCertificate0_chunk133 : stripCertificateChunkCheck30 0 stripCertificate0 34048 = true := by
  decide +kernel

theorem stripCertificate0_chunk134 : stripCertificateChunkCheck30 0 stripCertificate0 34304 = true := by
  decide +kernel

theorem stripCertificate0_chunk135 : stripCertificateChunkCheck30 0 stripCertificate0 34560 = true := by
  decide +kernel

end HalvingLines
