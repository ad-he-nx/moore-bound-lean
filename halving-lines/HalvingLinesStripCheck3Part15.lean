module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk120 : stripCertificateChunkCheck30 3 stripCertificate3 30720 = true := by
  decide +kernel

theorem stripCertificate3_chunk121 : stripCertificateChunkCheck30 3 stripCertificate3 30976 = true := by
  decide +kernel

theorem stripCertificate3_chunk122 : stripCertificateChunkCheck30 3 stripCertificate3 31232 = true := by
  decide +kernel

theorem stripCertificate3_chunk123 : stripCertificateChunkCheck30 3 stripCertificate3 31488 = true := by
  decide +kernel

theorem stripCertificate3_chunk124 : stripCertificateChunkCheck30 3 stripCertificate3 31744 = true := by
  decide +kernel

theorem stripCertificate3_chunk125 : stripCertificateChunkCheck30 3 stripCertificate3 32000 = true := by
  decide +kernel

theorem stripCertificate3_chunk126 : stripCertificateChunkCheck30 3 stripCertificate3 32256 = true := by
  decide +kernel

theorem stripCertificate3_chunk127 : stripCertificateChunkCheck30 3 stripCertificate3 32512 = true := by
  decide +kernel

end HalvingLines
