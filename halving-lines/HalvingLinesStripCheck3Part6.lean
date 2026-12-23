module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk48 : stripCertificateChunkCheck30 3 stripCertificate3 12288 = true := by
  decide +kernel

theorem stripCertificate3_chunk49 : stripCertificateChunkCheck30 3 stripCertificate3 12544 = true := by
  decide +kernel

theorem stripCertificate3_chunk50 : stripCertificateChunkCheck30 3 stripCertificate3 12800 = true := by
  decide +kernel

theorem stripCertificate3_chunk51 : stripCertificateChunkCheck30 3 stripCertificate3 13056 = true := by
  decide +kernel

theorem stripCertificate3_chunk52 : stripCertificateChunkCheck30 3 stripCertificate3 13312 = true := by
  decide +kernel

theorem stripCertificate3_chunk53 : stripCertificateChunkCheck30 3 stripCertificate3 13568 = true := by
  decide +kernel

theorem stripCertificate3_chunk54 : stripCertificateChunkCheck30 3 stripCertificate3 13824 = true := by
  decide +kernel

theorem stripCertificate3_chunk55 : stripCertificateChunkCheck30 3 stripCertificate3 14080 = true := by
  decide +kernel

end HalvingLines
